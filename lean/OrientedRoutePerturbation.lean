import HorizontalRouteCorridor
import CoordinateSwap
import Mathlib.Data.List.GetD

/-! Both first-axis orientations of the explicit adjusted routes. All
points, checkers and corridors are transported by the proved axis exchange. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths

def flipPoint (v : Bool) (p : Int × Int) : Int × Int := if v then AxisSwap.point p else p
def flipPath (v : Bool) (p : Path) : Path := if v then AxisSwap.path p else p

theorem flipPoint_twice (v : Bool) (p : Int × Int) : flipPoint v (flipPoint v p) = p := by
  cases v <;> rfl

theorem flipPath_length (v : Bool) (p : Path) : (flipPath v p).length = p.length := by
  cases v <;> simp [flipPath,AxisSwap.path]

theorem flipPath_head (v : Bool) (p : Path) :
    (flipPath v p).headD (0,0) = flipPoint v (p.headD (0,0)) := by
  cases v
  · rfl
  · exact List.headD_map (f := AxisSwap.point) (l := p) (a := (0,0))

theorem flipPath_last (v : Bool) (p : Path) :
    (flipPath v p).getLastD (0,0) = flipPoint v (p.getLastD (0,0)) := by
  cases v
  · rfl
  · exact List.getLastD_map (f := AxisSwap.point) (l := p) (a := (0,0))

theorem flipPath_getD (v : Bool) (p : Path) (i : Nat) :
    (flipPath v p).getD i (0,0) = flipPoint v (p.getD i (0,0)) := by
  cases v
  · rfl
  · exact List.getD_map p (0,0) AxisSwap.point

theorem flipPath_checked (v : Bool) (p : Path) (h : pathCheck p = true) :
    pathCheck (flipPath v p) = true := by
  cases v
  · exact h
  · exact AxisSwap.pathCheck_map p h

theorem nearPoint_flip (v : Bool) (K R : Int) (p q : Int × Int) :
    NearPoint K R (flipPoint v p) (flipPoint v q) ↔ NearPoint K R p q := by
  cases v
  · rfl
  · exact AxisSwap.nearPoint_map K R p q

theorem tube_flip (v : Bool) (K R : Int) (a b q : Int × Int) :
    Tube K R (flipPoint v a) (flipPoint v b) q ↔ Tube K R a b (flipPoint v q) := by
  cases v
  · rfl
  · exact AxisSwap.tube_map K R a b (AxisSwap.point q)

theorem trace_flip (v : Bool) (p : Path) (q : Int × Int) :
    Trace (flipPath v p) q ↔ Trace p (flipPoint v q) := by
  cases v
  · rfl
  · exact AxisSwap.trace_map p q

theorem corridor_flip (v : Bool) (K R : Int) (p : Path) (q : Int × Int) :
    Corridor K R (flipPath v p) q ↔ Corridor K R p (flipPoint v q) := by
  cases v
  · rfl
  · simp only [Corridor,flipPath,if_true,AxisSwap.segments_map,List.mem_map,
      exists_exists_and_eq_and,AxisSwap.segment]
    exact exists_congr (fun s => and_congr_right (fun _ => tube_flip true K R s.1 s.2 q))

structure OrientedForm where
  vertical : Bool
  form : Form

namespace OrientedForm

def points (f : OrientedForm) : Path := flipPath f.vertical f.form.points
def start (f : OrientedForm) : Int × Int := flipPoint f.vertical f.form.start
def finish (f : OrientedForm) : Int × Int := flipPoint f.vertical f.form.finish
def Valid (f : OrientedForm) : Prop := f.form.Valid
def adjusted (f : OrientedForm) (K : Int) (a b : Int × Int) : Path :=
  flipPath f.vertical (f.form.adjusted K (flipPoint f.vertical a) (flipPoint f.vertical b))

theorem endpoints (f : OrientedForm) :
    f.points.headD (0,0) = f.start ∧ f.points.getLastD (0,0) = f.finish := by
  simp only [points,start,finish,flipPath_head,flipPath_last,(f.form.endpoints).1,(f.form.endpoints).2]
  trivial

theorem valid_of_checked (f : OrientedForm) (h : pathCheck f.points = true) : f.Valid := by
  apply f.form.valid_of_checked
  cases hv : f.vertical
  · simpa only [points,flipPath,hv,Bool.false_eq_true,if_false] using h
  · have h' := flipPath_checked true f.points h
    simpa [points,flipPath,AxisSwap.path,hv,List.map_map,Function.comp_def,AxisSwap.point_twice] using h'

theorem adjusted_endpoints (f : OrientedForm) (K : Int) (a b : Int × Int) :
    (f.adjusted K a b).headD (0,0) = a ∧ (f.adjusted K a b).getLastD (0,0) = b ∧
    2 ≤ (f.adjusted K a b).length ∧ (f.adjusted K a b).length ≤ 4 := by
  have h := f.form.adjusted_endpoints K (flipPoint f.vertical a) (flipPoint f.vertical b)
  simpa only [adjusted,flipPath_head,flipPath_last,flipPath_length,h.1,h.2.1,flipPoint_twice] using
    (show a = a ∧ b = b ∧ 2 ≤ (f.form.adjusted K (flipPoint f.vertical a) (flipPoint f.vertical b)).length ∧
      (f.form.adjusted K (flipPoint f.vertical a) (flipPoint f.vertical b)).length ≤ 4 from ⟨rfl,rfl,h.2.2⟩)

theorem near_start (f : OrientedForm) {K R : Int} (a : Int × Int) (h : NearPoint K R f.start a) :
    NearPoint K R f.form.start (flipPoint f.vertical a) := by
  have h' := (nearPoint_flip f.vertical K R f.start a).mpr h
  simpa only [start,flipPoint_twice] using h'

theorem near_finish (f : OrientedForm) {K R : Int} (b : Int × Int) (h : NearPoint K R f.finish b) :
    NearPoint K R f.form.finish (flipPoint f.vertical b) := by
  have h' := (nearPoint_flip f.vertical K R f.finish b).mpr h
  simpa only [finish,flipPoint_twice] using h'

theorem adjusted_checked (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    pathCheck (f.adjusted K a b) = true :=
  flipPath_checked f.vertical _ (f.form.adjusted_checked hf hR hK _ _
    (f.near_start a ha) (f.near_finish b hb))

theorem adjusted_corridor (f : OrientedForm) {K R : Int} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (a b : Int × Int) (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b)
    (q : Int × Int) (hq : Trace (f.adjusted K a b) q) : Corridor K R f.points q :=
  (corridor_flip f.vertical K R f.form.points q).mpr
    (f.form.adjusted_corridor hR hK _ _ (f.near_start a ha) (f.near_finish b hb)
      _ ((trace_flip f.vertical _ q).mp hq))

#print axioms valid_of_checked
#print axioms adjusted_endpoints
#print axioms adjusted_checked
#print axioms adjusted_corridor

end OrientedForm
end CPGRoutePerturbation
