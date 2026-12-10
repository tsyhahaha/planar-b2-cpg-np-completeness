import GadgetRootForcing

/-! The negative-direction attachment lemma used to obtain a free endpoint in
the SAT core after deleting an attached copy of F. The positive local insertion
and its bend bound are separate outstanding geometric obligations. -/

set_option autoImplicit false

namespace CPGGadget

open CPGPolyline

theorem attachment_consumes_core_endpoint {n : Nat} (R : Representation n)
    (f : Fin 52 → Fin n) (injective : Function.Injective f)
    (induced : ∀ a b, R.adj (f a) (f b) = adj a b)
    (v : Fin n) (outside : ∀ a, v ≠ f a)
    (bridge : R.adj v (f (root 0)) = true)
    (no_extra : ∀ a, a ≠ root 0 → R.adj v (f a) = false) :
    ∃ b, (R.path v).endpoint b = R.contact v (f (root 0)) ∧
      ¬∃ c, (R.path v).endpoint b = (R.path (f (root 0))).endpoint c := by
  let S := R.restrict f injective
  have shape : S.adj = adj := funext (fun a => funext (induced a))
  have not_root_end : ¬∃ c, R.contact v (f (root 0)) =
      (R.path (f (root 0))).endpoint c := by
    rintro ⟨c,hc⟩
    obtain ⟨a,hne,hmem⟩ := all_root_endpoints_occupied S shape 0 c
    have hv := (R.contact_mem bridge).1
    rw [hc] at hv
    have ha := (R.adjacency v (f a) (outside a)).mpr ⟨_,hv,hmem⟩
    rw [no_extra a hne] at ha
    contradiction
  have covered := R.touch_only v (f (root 0)) (outside (root 0)) _
    (R.contact_mem bridge).1 (R.contact_mem bridge).2
  rcases covered with ⟨b,hb⟩ | h
  · refine ⟨b,hb.symm,?_⟩
    simpa [hb] using not_root_end
  · exact False.elim (not_root_end h)

/-- The consumed endpoint meets no other retained core path. -/
theorem attachment_leaves_free_core_endpoint {n : Nat} (R : Representation n)
    (f : Fin 52 → Fin n) (injective : Function.Injective f)
    (induced : ∀ a b, R.adj (f a) (f b) = adj a b)
    (v : Fin n) (outside : ∀ a, v ≠ f a)
    (bridge : R.adj v (f (root 0)) = true)
    (no_extra : ∀ a, a ≠ root 0 → R.adj v (f a) = false)
    (core : Set (Fin n))
    (root_outside : f (root 0) ∉ core)
    (root_no_extra : ∀ w, w ∈ core → w ≠ v → R.adj (f (root 0)) w = false) :
    ∃ b, ∀ w, w ∈ core → w ≠ v →
      (R.path v).endpoint b ∉ (R.path w).piece.trace := by
  obtain ⟨b,hb,_⟩ := attachment_consumes_core_endpoint R f injective induced v outside
    bridge no_extra
  refine ⟨b,?_⟩
  intro w hw hne hmem
  have hr : f (root 0) ≠ w := by intro h; apply root_outside; simpa [h] using hw
  have hon := (R.contact_mem bridge).2
  rw [← hb] at hon
  have ha := (R.adjacency (f (root 0)) w hr).mpr ⟨_,hon,hmem⟩
  rw [root_no_extra w hw hne] at ha
  contradiction

#print axioms attachment_consumes_core_endpoint
#print axioms attachment_leaves_free_core_endpoint

end CPGGadget
