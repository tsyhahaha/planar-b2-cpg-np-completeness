import SourceSubdivisionInitial

/-! Select the position-1 dart for every original connector incidence.
Positive implication incidences use dart 5 rather than dart 4. The selected
endpoints are distinct, nonfixed, and have the unchanged position-5 partner. -/

set_option autoImplicit false

namespace CPGSourceConnectorSelection
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourceIncidenceTargets

def select (f : CNF) (r : Fin (occurrenceCount f*3)) : Fin (occurrenceCount f*6) :=
  let z := finProdFinEquiv.symm r
  dart z.1 (![0,2,5] z.2)

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))

theorem select_label (r : Fin (occurrenceCount f*3)) :
    endpoint F P (select f r)=(F.satInput.normalized P).connector r 1 := by
  obtain ⟨⟨o,k⟩,rfl⟩ := finProdFinEquiv.surjective r
  fin_cases k <;> simp [select,endpoint_dart]

theorem select_partner_label (r : Fin (occurrenceCount f*3)) :
    endpoint F P ((expandedMap P C).edge (select f r))=(F.satInput.normalized P).connector r 5 := by
  obtain ⟨⟨o,k⟩,rfl⟩ := finProdFinEquiv.surjective r
  fin_cases k <;> simp [select,edge_dart,endpoint_dart]

theorem select_cover (z : Fin (occurrenceCount f*6)) :
    ∃ r, z=select f r ∨ z=(expandedMap P C).edge (select f r) := by
  obtain ⟨⟨o,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  change ∃ r, dart o k=select f r ∨ dart o k=(expandedMap P C).edge (select f r)
  fin_cases k
  · exact ⟨finProdFinEquiv (o,(0 : Fin 3)),Or.inl (by simp [select])⟩
  · exact ⟨finProdFinEquiv (o,(0 : Fin 3)),Or.inr (by simp [select,edge_dart])⟩
  · exact ⟨finProdFinEquiv (o,(1 : Fin 3)),Or.inl (by simp [select])⟩
  · exact ⟨finProdFinEquiv (o,(1 : Fin 3)),Or.inr (by simp [select,edge_dart])⟩
  · exact ⟨finProdFinEquiv (o,(2 : Fin 3)),Or.inr (by simp [select,edge_dart])⟩
  · exact ⟨finProdFinEquiv (o,(2 : Fin 3)),Or.inl (by simp [select])⟩

variable (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)

noncomputable def chosen (r : Fin (occurrenceCount f*3)) : Fin S.n := h.initialDart (select f r)

theorem chosen_label (r : Fin (occurrenceCount f*3)) :
    S.toSubdivision.label (chosen F P C hc hg h r)=(F.satInput.normalized P).connector r 1 :=
  (CPGSourceSubdivisionInitial.original_label F P C hc hg h (select f r)).trans (select_label F P r)

theorem chosen_partner_label (r : Fin (occurrenceCount f*3)) :
    S.toSubdivision.label (S.map.edge (chosen F P C hc hg h r))=(F.satInput.normalized P).connector r 5 := by
  have he := congrArg S.toSubdivision.label (h.initialDart_edge (select f r))
  exact he.trans ((CPGSourceSubdivisionInitial.original_label F P C hc hg h
    ((expandedMap P C).edge (select f r))).trans (select_partner_label F P C r))

theorem chosen_injective : Function.Injective (chosen F P C hc hg h) := by
  intro r s he
  have hh := (chosen_label F P C hc hg h r).symm.trans
    ((congrArg S.toSubdivision.label he).trans (chosen_label F P C hc hg h s))
  simpa [CPGSATCore.Instance.connector] using hh

theorem chosen_nonfixed (r : Fin (occurrenceCount f*3)) :
    chosen F P C hc hg h r≠S.toSubdivision.map.node (chosen F P C hc hg h r) :=
  CPGSourceSubdivisionInitial.original_nonfixed F P C hc hg h (select f r)

theorem chosen_partner_ne (r s : Fin (occurrenceCount f*3)) :
    S.map.edge (chosen F P C hc hg h r)≠chosen F P C hc hg h s := by
  intro he
  have hh := (chosen_partner_label F P C hc hg h r).symm.trans
    ((congrArg S.toSubdivision.label he).trans (chosen_label F P C hc hg h s))
  simp [CPGSATCore.Instance.connector] at hh

#print axioms select_label
#print axioms select_partner_label
#print axioms select_cover
#print axioms chosen_label
#print axioms chosen_partner_label
#print axioms chosen_injective
#print axioms chosen_nonfixed
#print axioms chosen_partner_ne

end CPGSourceConnectorSelection
