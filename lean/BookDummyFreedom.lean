import BookCorePaths

/-! An unused slot of the exact normalized SAT instance receives a genuine
one-port template path. Its final endpoint is free in the entire actual path
family, because no incidence can select this slot. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGTemplatePortSelection

variable {nv nc no : Nat}

def clausePortPathIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (j : Fin 3) : Fin 10 :=
  ⟨7+(permutation (S.clauseTemplate M a ha c).matching j).val,by
    have h := (permutation (S.clauseTemplate M a ha c).matching j).isLt
    omega⟩

theorem clausePortPathIndex_eq_term (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (c : Fin nc ⊕ Fin no) (j : Fin 3) :
    (S.clausePortPathIndex M a ha c j).val = term (S.clauseTemplateIndex M a ha c)
      (permutation (S.clauseTemplate M a ha c).matching j) := by
  change 7+(permutation (S.clauseTemplate M a ha c).matching j).val =
    (if (S.clauseTemplate M a ha c).template.val+4 < 4 then 5 else 7) +
      (permutation (S.clauseTemplate M a ha c).matching j).val
  have h : ¬(S.clauseTemplate M a ha c).template.val+4 < 4 := by omega
  rw [if_neg h]

theorem unused_slot_no_incidence (S : Input nv nc no) (M : Int)
    (c : Fin nc ⊕ Fin no) (j : Fin 3) (hu : (S.normalized M).Unused (finSumFinEquiv c,j))
    (e : Incidence no) (hc : S.incidenceClause e = c) : S.incidenceClausePort e ≠ j := by
  intro hj
  apply hu (Incidence.index e)
  apply Prod.ext
  · change (S.normalized M).clause (Incidence.index e) = finSumFinEquiv c
    rw [S.incidence_clause_matches,hc]
  · change (S.normalized M).clausePort (Incidence.index e) = j
    rw [S.incidence_clause_port_matches,hj]

theorem unused_slot_ne_zero (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (c : Fin nc ⊕ Fin no) (j : Fin 3)
    (hu : (S.normalized M).Unused (finSumFinEquiv c,j)) : j ≠ S.zeroPort M a ha c := by
  obtain ⟨e,hc,hp⟩ := S.zero_port_occupied M a ha c
  intro hj
  exact S.unused_slot_no_incidence M c j hu e hc (hp.trans hj.symm)

theorem unused_slot_value (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (c : Fin nc ⊕ Fin no) (j : Fin 3)
    (hu : (S.normalized M).Unused (finSumFinEquiv c,j)) :
    value (S.clauseTemplateIndex M a ha c) (permutation (S.clauseTemplate M a ha c).matching j) = true := by
  have hv := selectClause_value (S.zeroPort M a ha c) (S.clauseDirections M c)
    (S.clauseDirections_injective M c) j
  change value (S.clauseTemplateIndex M a ha c) (permutation (S.clauseTemplate M a ha c).matching j) =
    decide (j ≠ S.zeroPort M a ha c) at hv
  rw [hv]
  exact decide_eq_true (S.unused_slot_ne_zero M a ha c j hu)

theorem corePath_unused_port_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (j : Fin 3) (hu : (S.normalized M).Unused (finSumFinEquiv c,j)) :
    S.CorePathFree M a ha (.inr (.inl (c,S.clausePortPathIndex M a ha c j))) := by
  apply S.corePath_clause_free hm hlevels a ha
  · rw [S.clausePortPathIndex_eq_term]
    exact (one_endpoint_free _ _ _ (S.unused_slot_value M a ha c j hu)).2
  · intro e hc hh
    rw [S.clausePortPathIndex_eq_term] at hh
    simp only [clauseStubSlot,←hc] at hh
    have hj : permutation (S.clauseTemplate M a ha c).matching j =
        permutation (S.clauseTemplate M a ha c).matching (S.incidenceClausePort e) := by
      apply Fin.ext
      simp only [term] at hh
      omega
    exact S.unused_slot_no_incidence M c j hu e hc.symm
      (matching_injective (S.clauseTemplate M a ha c).matching hj).symm

#print axioms unused_slot_no_incidence
#print axioms unused_slot_ne_zero
#print axioms unused_slot_value
#print axioms corePath_unused_port_free

end CPGBookOccurrenceLayout.Input
