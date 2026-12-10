import CycleEndpointForcing

/-! The available endpoint of each C4 path meets the interior of another C4
path. This is the local geometric forcing used by the SAT variable wheel. -/

set_option autoImplicit false

namespace CPGCycleEndpoint.RootContacts

variable (R : RootContacts)

theorem available_contact_incident (i r : Root) (h : R.contact i = R.available r) :
    r = left i ∨ r = right i := by
  rcases R.cover i with ⟨b,hb⟩ | ⟨b,hb⟩
  · have bit := R.contact_bit_available i (left i) b (Or.inl rfl) hb
    have eq : R.available r = R.available (left i) := by
      simpa [available,bit] using h.symm.trans hb
    exact Or.inl (R.available_injective eq)
  · have bit := R.contact_bit_available i (right i) b (Or.inr rfl) hb
    have eq : R.available r = R.available (right i) := by
      simpa [available,bit] using h.symm.trans hb
    exact Or.inr (R.available_injective eq)

theorem available_endpoint_meets_interior (r : Root) (b : Bool)
    (hb : b ≠ R.blocked r) :
    ∃ s : Root, s ≠ r ∧ R.endpoint r b ∈ R.trace s ∧
      ¬∃ c, R.endpoint r b = R.endpoint s c := by
  obtain ⟨i,hi⟩ := R.all_available_endpoints_used r b hb
  have bit : b = !(R.blocked r) := by
    cases b <;> cases hc : R.blocked r <;> simp_all
  have av : R.contact i = R.available r := by simpa [available,bit] using hi
  rcases R.available_contact_incident i r av with hl|hr
  · subst r
    refine ⟨right i,Ne.symm (edge_distinct i),?_,?_⟩
    · simpa [hi] using R.on_right i
    · intro hc
      apply R.no_endpoint_endpoint_contact i ⟨b,hi⟩
      obtain ⟨c,hc⟩ := hc
      exact ⟨c,hi.trans hc⟩
  · subst r
    refine ⟨left i,edge_distinct i,?_,?_⟩
    · simpa [hi] using R.on_left i
    · rintro ⟨c,hc⟩
      exact R.no_endpoint_endpoint_contact i ⟨c,hi.trans hc⟩ ⟨b,hi⟩

#print axioms available_contact_incident
#print axioms available_endpoint_meets_interior

end CPGCycleEndpoint.RootContacts
