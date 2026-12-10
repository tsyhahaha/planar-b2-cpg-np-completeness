import PerturbationIntervals

/-! Three explicit horizontal-first route forms and their endpoint-adjusted
paths. An aligned straight route stays straight; otherwise its midpoint dogleg
has two bends. No lower bound is assumed for that new middle segment. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths

inductive Form where
  | line (x t y : Int)
  | corner (x t y z : Int)
  | detour (x u t y z : Int)

namespace Form

def points : Form → Path
  | .line x t y => straight x t y
  | .corner x t y z => elbow x t y z
  | .detour x u t y z => around x u t y z

def start : Form → Int × Int
  | .line x _ y => (x,y)
  | .corner x _ y _ => (x,y)
  | .detour x _ _ y _ => (x,y)

def finish : Form → Int × Int
  | .line _ t y => (t,y)
  | .corner _ t _ z => (t,z)
  | .detour _ _ t _ z => (t,z)

def Valid : Form → Prop
  | .line x t _ => x ≠ t
  | .corner x t y z => x ≠ t ∧ y ≠ z
  | .detour x u t y z => x ≠ u ∧ u ≠ t ∧ y ≠ z

theorem checked (f : Form) (hf : f.Valid) : pathCheck f.points = true := by
  cases f with
  | line x t y => exact straight_check hf
  | corner x t y z => exact elbow_check hf.1 hf.2
  | detour x u t y z => exact around_check hf.1 hf.2.1 hf.2.2

theorem valid_of_checked (f : Form) (hf : pathCheck f.points = true) : f.Valid := by
  cases f with
  | line x t y =>
      have h := (axial_properties (x,y) (t,y) ((pathCheck_two _ _).mp hf)).1
      exact fun he => h (by simp [he])
  | corner x t y z =>
      have h := (pathCheck_three (x,y) (t,y) (t,z)).mp hf
      have hx := (axial_properties _ _ h.1).1
      have hy := (axial_properties _ _ h.2.1).1
      exact ⟨fun he => hx (by simp [he]),fun he => hy (by simp [he])⟩
  | detour x u t y z =>
      have h := (pathCheck_four (x,y) (u,y) (u,z) (t,z)).mp hf
      have hx := (axial_properties _ _ h.1).1
      have hy := (axial_properties _ _ h.2.1).1
      have ht := (axial_properties _ _ h.2.2.1).1
      exact ⟨fun he => hx (by simp [he]),fun he => ht (by simp [he]),fun he => hy (by simp [he])⟩

theorem endpoints (f : Form) :
    f.points.headD (0,0) = f.start ∧ f.points.getLastD (0,0) = f.finish := by
  cases f <;> simp [points,start,finish,straight,elbow,around]

def adjusted (f : Form) (K : Int) (a b : Int × Int) : Path :=
  match f with
  | .line _ _ _ => if a.2 = b.2 then straight a.1 b.1 a.2
    else around a.1 ((a.1+b.1)/2) b.1 a.2 b.2
  | .corner _ _ _ _ => elbow a.1 b.1 a.2 b.2
  | .detour _ u _ _ _ => around a.1 (K*u) b.1 a.2 b.2

theorem adjusted_endpoints (f : Form) (K : Int) (a b : Int × Int) :
    (f.adjusted K a b).headD (0,0) = a ∧ (f.adjusted K a b).getLastD (0,0) = b ∧
    2 ≤ (f.adjusted K a b).length ∧ (f.adjusted K a b).length ≤ 4 := by
  cases f
  · unfold adjusted
    split_ifs with h <;> simp [straight,around,Prod.ext_iff,h]
  · simp [adjusted,elbow]
  · simp [adjusted,around]

theorem adjusted_checked (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    pathCheck (f.adjusted K a b) = true := by
  have hK' : 2*R < K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_order hR hK' hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hm := midpoint_separated hR hK hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      unfold adjusted
      split_ifs with hy
      · exact straight_check hx.2
      · exact around_check (by omega) (by omega) hy
  | corner x t y z =>
      have hx := coordinate_order hR hK' hf.1 ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hy := coordinate_order hR hK' hf.2 ha.2.2 hb.2.2
      exact elbow_check hx.2 hy.2
  | detour x u t y z =>
      have hx := coordinate_order hR hK' hf.1 ⟨ha.1,ha.2.1⟩ (exact_near hR (x := u))
      have ht := coordinate_order hR hK' hf.2.1 (exact_near hR (x := u)) ⟨hb.1,hb.2.1⟩
      have hy := coordinate_order hR hK' hf.2.2 ha.2.2 hb.2.2
      exact around_check hx.2 ht.2 hy.2

#print axioms valid_of_checked
#print axioms adjusted_endpoints
#print axioms adjusted_checked

end Form
end CPGRoutePerturbation
