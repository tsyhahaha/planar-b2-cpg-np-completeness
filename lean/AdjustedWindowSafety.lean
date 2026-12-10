import CanonicalConnectorWindows
import AdjustedConnector

/-! The actual endpoint-perturbed routes satisfy the canonical end-window
conditions. The midpoint dogleg may be thin, but its final leg points outward;
an original returning route retains a large vertical separation. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGRoutePerturbation.Form
open CPGIntegerRouteClearance CPGConnectorChain CPGCanonicalConnector

theorem adjusted_window_safe (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    (f.adjustedForm K a b).normalShape.WindowSafe := by
  have hpos : 0 ≤ K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_abs_gap hpos hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hm := midpoint_separated hR (by omega) hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hfirst := midpoint_first_gap (a := a.1) (b := b.1) (by decide : (0:Int) ≤ 1000)
        (show 2*1000+2 ≤ |b.1-a.1| by omega)
      have hlast := midpoint_first_gap (a := b.1) (b := a.1) (by decide : (0:Int) ≤ 1000)
        (show 2*1000+2 ≤ |a.1-b.1| by rw [abs_sub_comm]; omega)
      simp only [add_comm b.1 a.1] at hlast
      simp only [adjustedForm]
      split_ifs with hy
      · simpa only [normalShape,Shape.WindowSafe] using (show 1000 ≤ |b.1-a.1| by omega)
      · simp only [normalShape,Shape.WindowSafe,signed,decide_eq_true_eq]
        simp only [abs_formula] at hfirst hlast ⊢
        split_ifs at hfirst hlast ⊢ <;> omega
  | corner x t y z =>
      have hx := coordinate_abs_gap hpos hf.1 ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hy := coordinate_abs_gap hpos hf.2 ha.2.2 hb.2.2
      simp only [adjustedForm,normalShape,Shape.WindowSafe]
      exact ⟨by omega,by omega⟩
  | detour x u t y z =>
      have hx := coordinate_abs_gap hpos hf.1 ⟨ha.1,ha.2.1⟩ (exact_near hR (x := u))
      have ht := coordinate_abs_gap hpos hf.2.1 (exact_near hR (x := u)) ⟨hb.1,hb.2.1⟩
      have hy := coordinate_abs_gap hpos hf.2.2 ha.2.2 hb.2.2
      simp only [adjustedForm,normalShape,Shape.WindowSafe,signed,decide_eq_true_eq]
      simp only [abs_formula] at hx ht hy ⊢
      split_ifs at hx ht hy ⊢ <;> omega

#print axioms adjusted_window_safe

end CPGRoutePerturbation.Form
