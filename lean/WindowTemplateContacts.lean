import LocalStubContacts
import SingletonContactSafety
import BookConnectorWindows

/-! Combine an exact connector window view with a selected template.
This yields the actual Boolean contact and pair-safety predicates, including
nonedges and explicit exclusion of overlapping segments. -/

set_option autoImplicit false

namespace CPGPlacedTemplateWindows
open CPGCoordinateCertificate CPGVariableCyclePaths CPGIntegerRouteClearance CPGCoreTemplatePorts

def templatePath (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8) (w : Nat) : Path :=
  placedPath K v ((CPGCoreTemplateSymmetry.paths i s).getD w [])

theorem templatePath_checked (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) :
    pathCheck (templatePath K v i s w.val) = true :=
  (frame K v).short_checked_map _ (drawing_path (CPGCoreTemplateSymmetry.all_valid i s) w)
    (CPGCoreTemplateSymmetry.all_short i s _ (getD_mem_paths _ w))

theorem templatePath_near (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) (q : Int × Int)
    (hq : Trace (templatePath K v i s w.val) q) : NearPoint K 20 v q :=
  placed_trace_near K v i s _ (getD_mem_paths _ w) q hq

theorem templatePath_tip_window (K : Int) (v : Int × Int) (i : Fin 6) (j : Fin 3) (s : Fin 8)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) (q : Int × Int)
    (hq : Trace (templatePath K v i s w.val) q) :
    NearPoint 1 41 ((frame K v).point (tip i j s)) q := by
  have hp : NearPoint K 20 v ((frame K v).point (tip i j s)) := placedTip_near K v i j s
  have hn := near_common_center _ _ q hp (templatePath_near K v i s w q hq)
  unfold NearPoint at hn ⊢
  omega

end CPGPlacedTemplateWindows

namespace CPGConnectorChain.WindowView
open CPGCoordinateCertificate CPGVariableCyclePaths CPGIntegerRouteClearance CPGCoreTemplatePorts
open CPGPlacedTemplateWindows CPGLocalConnectorStubs

variable (K : Int) (v : Int × Int) (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3)
variable (ha : mode = 0 ∨ value i j = true) {C : Data} {index : Fin 5}
variable (hv : WindowView C ((frame K v).point (tip i j s)) index (placedPath K v (stub i j s mode)))
include ha hv

theorem template_intersection (k : Fin 5) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) :
    (Trace (C.path k) q ∧ Trace (templatePath K v i s w.val) q) ↔
      k = index ∧ w.val = term i j ∧ q = (frame K v).point (tip i j s) := by
  constructor
  · rintro ⟨hk,hw⟩
    have hn := templatePath_tip_window K v i j s w q hw
    obtain ⟨hindex,hs⟩ := (hv.trace k q hn).mp hk
    exact ⟨hindex,(placed_stub_template_intersection K v i j s mode ha w q).mp ⟨hs,hw⟩⟩
  · rintro ⟨rfl,hw,rfl⟩
    have hs : Trace (placedPath K v (stub i j s mode)) ((frame K v).point (tip i j s)) :=
      ((frame K v).trace_map _ _).mpr (stub_tip i j s mode)
    have ht : Trace (templatePath K v i s w.val) ((frame K v).point (tip i j s)) := by
      apply ((frame K v).trace_map _ _).mpr
      simpa only [hw] using template_tip i j s
    exact ⟨(hv.trace k _ (by simp [NearPoint])).mpr ⟨rfl,hs⟩,ht⟩

theorem template_touch (k : Fin 5) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) (hk : Trace (C.path k) q) (hw : Trace (templatePath K v i s w.val) q) :
    q ∈ CPGCoordinateCertificate.ends (C.path k) ∨
      q ∈ CPGCoordinateCertificate.ends (templatePath K v i s w.val) := by
  have hn := templatePath_tip_window K v i j s w q hw
  obtain ⟨hindex,hs⟩ := (hv.trace k q hn).mp hk
  have he := placed_stub_template_touch K v i j s mode ha w q hs hw
  rcases he with he|he
  · exact Or.inl ((hv.ends k q hn).mpr ⟨hindex,he⟩)
  · exact Or.inr he

theorem template_pairSafe (hc : C.Valid) (k : Fin 5)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) :
    pairSafe (C.path k) (templatePath K v i s w.val) = true := by
  apply pairSafe_of_singleton _ _ (hc.checked k) (templatePath_checked K v i s w) ((frame K v).point (tip i j s))
  · intro q hk hw
    exact ((template_intersection K v i j s mode ha hv k w q).mp ⟨hk,hw⟩).2.2
  · exact template_touch K v i j s mode ha hv k w

theorem template_contact (hc : C.Valid) (k : Fin 5)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) :
    contact (C.path k) (templatePath K v i s w.val) = decide (k = index ∧ w.val = term i j) := by
  apply Bool.eq_iff_iff.mpr
  rw [checked_contact_iff _ _ (hc.checked k) (templatePath_checked K v i s w),decide_eq_true_eq]
  simp_rw [template_intersection K v i j s mode ha hv k w]
  simp

#print axioms template_intersection
#print axioms template_touch
#print axioms template_pairSafe
#print axioms template_contact

end CPGConnectorChain.WindowView
