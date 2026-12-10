import CanonicalConnector
import ConnectorIsometry
import FiveSegmentSimplicity

/-! Normalize any horizontal-first route form by signed translation.
The canonical construction has the exact previously proved five-segment
skeleton; its unit tails are now selected using the whole route. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGRoutePerturbation.Form
open CPGCoordinateCertificate CPGVariableCyclePaths CPGCoreTemplatePorts
open CPGConnectorChain CPGRouteSubdivision

def firstX : Form → Int
  | .line _ t _ => t
  | .corner _ t _ _ => t
  | .detour _ u _ _ _ => u

def normalDirection : Form → Fin 4
  | .line x t _ => if t < x then 3 else 1
  | .corner x t _ _ => if t < x then 3 else 1
  | .detour x u _ _ _ => if u < x then 3 else 1

def normalFrame : Form → Frame
  | .line x t y => ⟨(x,y),decide (t < x),false,false⟩
  | .corner x t y z => ⟨(x,y),decide (t < x),decide (z < y),false⟩
  | .detour x u _ y z => ⟨(x,y),decide (u < x),decide (z < y),false⟩

def normalShape : Form → CPGCanonicalConnector.Shape
  | .line x t _ => .line |t-x|
  | .corner x t y z => .corner |t-x| |z-y|
  | .detour x u t y z => .detour |u-x| |z-y| (signed (decide (u < x)) (t-x))

theorem firstX_eq (f : Form) : (f.points.getD 1 (0,0)).1 = f.firstX := by cases f <;> rfl

theorem abs_formula (x : Int) : |x| = if x < 0 then -x else x := by
  by_cases h : x < 0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (by omega : 0 ≤ x)]

theorem normalShape_valid (f : Form) (hf : f.Valid) (hgap : 1000 ≤ |f.firstX-f.start.1|) :
    f.normalShape.Valid := by
  cases f <;> simp only [Valid,firstX,start] at hf hgap
  all_goals simp [normalShape,CPGCanonicalConnector.Shape.Valid,signed]
  all_goals try split_ifs
  all_goals try simp only [abs_formula] at hgap ⊢
  all_goals try split_ifs at hgap ⊢
  all_goals omega

theorem normal_direction (f : Form) (d : Fin 4)
    (hd : outward d f.start (f.points.getD 1 (0,0))) : d = f.normalDirection := by
  cases f <;> fin_cases d <;> simp [outward,points,start,straight,elbow,around] at hd
  all_goals simp [normalDirection]
  all_goals omega

theorem normal_points (f : Form) :
    f.normalFrame.path f.normalShape.points = five f.points f.normalDirection := by
  cases f <;> simp [normalFrame,normalShape,normalDirection,Frame.path,Frame.point,signed,
    points,CPGCanonicalConnector.Shape.points,straight,elbow,around,five,CPGRouteSubdivision.step]
  all_goals try split_ifs
  all_goals try simp only [abs_formula]
  all_goals try split_ifs
  all_goals simp_all [Prod.ext_iff]
  all_goals omega

theorem normal_points_direction (f : Form) (d : Fin 4)
    (hd : outward d f.start (f.points.getD 1 (0,0))) :
    f.normalFrame.path f.normalShape.points = five f.points d := by
  rw [f.normal_direction d hd]
  exact f.normal_points

def connector (f : Form) (rev : Bool) : Data := (f.normalShape.chain rev).map f.normalFrame

theorem connector_valid (f : Form) (hf : f.Valid) (hgap : 1000 ≤ |f.firstX-f.start.1|)
    (rev : Bool) : (f.connector rev).Valid :=
  (f.normalShape.chain rev).valid_map (f.normalShape.valid (f.normalShape_valid hf hgap) rev) f.normalFrame

#print axioms normalShape_valid
#print axioms normal_points
#print axioms connector_valid

end CPGRoutePerturbation.Form
