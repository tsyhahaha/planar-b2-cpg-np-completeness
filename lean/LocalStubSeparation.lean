import LocalConnectorStubs
import PlacedTemplateWindows

/-! Distinct allowed port stubs at one template are disjoint, including
their unit tails. The exact finite check is exported as a trace theorem. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGLocalConnectorStubs
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGVariableCyclePaths CPGPlacedTemplateWindows
open CPGConnectorChain

theorem stub_checked : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8, ∀ mode : Fin 3,
    pathCheck (stub i j s mode) = true := by decide

theorem stub_no_contact : ∀ i : Fin 6, ∀ s : Fin 8, ∀ j k : Fin 3, ∀ a b : Fin 3,
    j ≠ k → (a = 0 ∨ value i j = true) → (b = 0 ∨ value i k = true) →
    contact (stub i j s a) (stub i k s b) = false := by decide

theorem contact_false_disjoint (p r : Path) (hp : pathCheck p = true) (hr : pathCheck r = true)
    (hn : contact p r = false) (q : Int × Int) : ¬(Trace p q ∧ Trace r q) := by
  rintro ⟨⟨s,hs,hq⟩,⟨t,ht,hrq⟩⟩
  have yes : contact p r = true := by
    simp only [contact,List.any_eq_true,bne_iff_ne]
    refine ⟨s,hs,t,ht,?_⟩
    intro hnone
    exact intersection_none s t (pathCheck_axial hp s hs) (pathCheck_axial hr t ht) hnone q ⟨hq,hrq⟩
  rw [hn] at yes
  contradiction

theorem stubs_disjoint (i : Fin 6) (s : Fin 8) (j k : Fin 3) (a b : Fin 3)
    (hjk : j ≠ k) (ha : a = 0 ∨ value i j = true) (hb : b = 0 ∨ value i k = true)
    (q : Int × Int) : ¬(Trace (stub i j s a) q ∧ Trace (stub i k s b) q) :=
  contact_false_disjoint _ _ (stub_checked i j s a) (stub_checked i k s b)
    (stub_no_contact i s j k a b hjk ha hb) q

theorem placed_stubs_disjoint (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (j k : Fin 3) (a b : Fin 3) (hjk : j ≠ k)
    (ha : a = 0 ∨ value i j = true) (hb : b = 0 ∨ value i k = true) (q : Int × Int) :
    ¬(Trace (placedPath K v (stub i j s a)) q ∧ Trace (placedPath K v (stub i k s b)) q) := by
  obtain ⟨r,rfl⟩ := (frame K v).surjective q
  simpa only [placedPath,(frame K v).trace_map] using stubs_disjoint i s j k a b hjk ha hb r

#print axioms stub_checked
#print axioms stub_no_contact
#print axioms stubs_disjoint
#print axioms placed_stubs_disjoint

end CPGLocalConnectorStubs
