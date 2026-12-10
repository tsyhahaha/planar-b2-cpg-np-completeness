import HorizontalConnectorSkeleton
import OrientedRouteDirections

/-! Internal B1 chains on the actual endpoint-adjusted route. Tail choices
use the whole route, including when a middle segment has length one. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths CPGConnectorChain

namespace Form

def adjustedForm (f : Form) (K : Int) (a b : Int × Int) : Form :=
  match f with
  | .line _ _ _ => if a.2 = b.2 then .line a.1 b.1 a.2
      else .detour a.1 ((a.1+b.1)/2) b.1 a.2 b.2
  | .corner _ _ _ _ => .corner a.1 b.1 a.2 b.2
  | .detour _ u _ _ _ => .detour a.1 (K*u) b.1 a.2 b.2

theorem adjustedForm_points (f : Form) (K : Int) (a b : Int × Int) :
    (f.adjustedForm K a b).points = f.adjusted K a b := by
  cases f <;> simp only [adjustedForm,adjusted]
  · split_ifs <;> rfl
  · rfl
  · rfl

theorem adjustedForm_endpoints (f : Form) (K : Int) (a b : Int × Int) :
    (f.adjustedForm K a b).start = a ∧ (f.adjustedForm K a b).finish = b := by
  have h := (f.adjustedForm K a b).endpoints
  rw [f.adjustedForm_points] at h
  exact ⟨h.1.symm.trans (f.adjusted_endpoints K a b).1,
    h.2.symm.trans (f.adjusted_endpoints K a b).2.1⟩

theorem adjustedForm_valid (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    (f.adjustedForm K a b).Valid := by
  apply (f.adjustedForm K a b).valid_of_checked
  rw [f.adjustedForm_points]
  exact f.adjusted_checked hf hR hK a b ha hb

theorem adjustedForm_gap (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    1000 ≤ |(f.adjustedForm K a b).firstX-(f.adjustedForm K a b).start.1| := by
  rw [←(f.adjustedForm K a b).firstX_eq,f.adjustedForm_points,(f.adjustedForm_endpoints K a b).1]
  exact f.adjusted_first_gap hf hR (by decide) (by omega) a b ha hb

end Form

def swapFrame (v : Bool) : Frame := ⟨(0,0),false,false,v⟩

theorem swapFrame_point (v : Bool) (p : Int × Int) : (swapFrame v).point p = flipPoint v p := by
  cases v <;> simp [swapFrame,Frame.point,signed,flipPoint,AxisSwap.point]

namespace OrientedForm

def connectorForm (f : OrientedForm) (K : Int) (a b : Int × Int) : Form :=
  f.form.adjustedForm K (flipPoint f.vertical a) (flipPoint f.vertical b)

def connector (f : OrientedForm) (K : Int) (a b : Int × Int) (rev : Bool) : Data :=
  ((f.connectorForm K a b).connector rev).map (swapFrame f.vertical)

theorem connector_valid (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (rev : Bool) :
    (f.connector K a b rev).Valid :=
  ((f.connectorForm K a b).connector rev).valid_map
    ((f.connectorForm K a b).connector_valid
      (f.form.adjustedForm_valid hf hR (by omega) _ _ (f.near_start a ha) (f.near_finish b hb))
      (f.form.adjustedForm_gap hf hR hK _ _ (f.near_start a ha) (f.near_finish b hb)) rev)
    (swapFrame f.vertical)

theorem connector_endpoints (f : OrientedForm) (K : Int) (a b : Int × Int) (rev : Bool) :
    (f.connector K a b rev).node 0 = (if rev then b else a) ∧
    (f.connector K a b rev).node 5 = (if rev then a else b) := by
  have h := (f.connectorForm K a b).connector_endpoints rev
  have he := f.form.adjustedForm_endpoints K (flipPoint f.vertical a) (flipPoint f.vertical b)
  change (swapFrame f.vertical).point _ = _ ∧ (swapFrame f.vertical).point _ = _
  rw [h.1,h.2]
  change (swapFrame f.vertical).point (if rev then (f.form.adjustedForm K _ _).finish else (f.form.adjustedForm K _ _).start) = _ ∧ _
  cases rev <;> simp only [connectorForm,Bool.false_eq_true,if_false,if_true,he.1,he.2,swapFrame_point,flipPoint_twice]
  all_goals trivial

theorem connector_neighborhood (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (rev : Bool)
    (i : Fin 5) (q : Int × Int) (hq : Trace ((f.connector K a b rev).path i) q) :
    ∃ p, Trace (f.adjusted K a b) p ∧ NearPoint 1 1 p q := by
  have htrace := (swapFrame f.vertical).trace_map (((f.connectorForm K a b).connector rev).path i)
    (flipPoint f.vertical q)
  simp only [swapFrame_point,flipPoint_twice] at htrace
  have hq' := htrace.mp hq
  obtain ⟨p,hp,hpq⟩ := (f.connectorForm K a b).connector_neighborhood
    (f.form.adjustedForm_valid hf hR (by omega) _ _ (f.near_start a ha) (f.near_finish b hb))
    (f.form.adjustedForm_gap hf hR hK _ _ (f.near_start a ha) (f.near_finish b hb)) rev i _ hq'
  refine ⟨flipPoint f.vertical p,?_,?_⟩
  · apply (trace_flip f.vertical _ _).mpr
    simpa only [flipPoint_twice,connectorForm,Form.adjustedForm_points] using hp
  · have hn := (swapFrame f.vertical).unit_map p (flipPoint f.vertical q) hpq
    simpa only [swapFrame_point,flipPoint_twice] using hn

#print axioms connector_valid
#print axioms connector_endpoints
#print axioms connector_neighborhood

end OrientedForm
end CPGRoutePerturbation
