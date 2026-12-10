import BookLocalAdjacency

/-! Exact adjacency between internal connector paths and every local path.
The endpoint specializations use proved label injectivity, and exclude dummy
ports using the actual normalized-instance Unused predicate. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGConnectorChain

variable {nv nc no : Nat}

theorem variablePortPathIndex_eq_term (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (e : Incidence no) : (S.variablePortPathIndex M a e).val =
      term (S.variableTemplateIndex M a (S.incidenceVariable M e)) (S.variableStubSlot M a e) := by
  change 5+(S.variableStubSlot M a e).val =
    (if (S.variableTemplate M a (S.incidenceVariable M e)).template.val < 4 then 5 else 7) +
      (S.variableStubSlot M a e).val
  rw [if_pos (S.variableTemplate M a (S.incidenceVariable M e)).template.isLt]

theorem coreContact_internal_variable (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (v : Fin no) (w : Fin 8) :
    S.coreContact M a ha (.inr (.inr (e,k))) (.inl (v,w)) =
      decide ((Sum.inl (v,w) : CorePathIndex nc no) = S.variableEndLabel M a e ∧
        k = if S.connectorReverse M a e then 4 else 0) := by
  change contact ((S.connectorChain M a ha e).path k) (S.variableLocalPath M a v w) = _
  by_cases hv : v = S.incidenceVariable M e
  · subst v
    have h := (S.connector_variable_local_pair hm hlevels a ha e k w).2
    rw [←S.variablePortPathIndex_eq_term] at h
    simpa only [variableEndLabel,Sum.inl.injEq,Prod.mk.injEq,true_and,Fin.ext_iff,and_comm] using h
  · have h := contact_eq_false_of_disjoint _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
      (S.variableLocalPath_checked M a v w)
      (S.connector_variable_nonport_disjoint hm hlevels a ha e k v w (fun he => False.elim (hv he)))
    simpa only [variableEndLabel,Sum.inl.injEq,Prod.mk.injEq,hv,false_and,decide_false] using h

theorem coreContact_internal_clause (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (c : Fin nc ⊕ Fin no) (w : Fin 10) :
    S.coreContact M a ha (.inr (.inr (e,k))) (.inr (.inl (c,w))) =
      decide ((Sum.inr (Sum.inl (c,w)) : CorePathIndex nc no) = S.clauseEndLabel M a ha e ∧
        k = if S.connectorReverse M a e then 0 else 4) := by
  change contact ((S.connectorChain M a ha e).path k) (S.clauseLocalPath M a ha c w) = _
  by_cases hc : c = S.incidenceClause e
  · subst c
    have h := (S.connector_clause_local_pair hm hlevels a ha e k w).2
    have ht : (S.clausePortPathIndex M a ha (S.incidenceClause e) (S.incidenceClausePort e)).val =
        term (S.clauseTemplateIndex M a ha (S.incidenceClause e)) (S.clauseStubSlot M a ha e) :=
      S.clausePortPathIndex_eq_term M a ha (S.incidenceClause e) (S.incidenceClausePort e)
    rw [←ht] at h
    simpa only [clauseEndLabel,clausePortLabel,Sum.inr.injEq,Sum.inl.injEq,
      Prod.mk.injEq,true_and,Fin.ext_iff,and_comm] using h
  · have h := contact_eq_false_of_disjoint _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
      (S.clauseLocalPath_checked M a ha c w)
      (S.connector_clause_nonport_disjoint hm hlevels a ha e k c w (fun he => False.elim (hc he)))
    simpa only [clauseEndLabel,clausePortLabel,Sum.inr.injEq,Sum.inl.injEq,
      Prod.mk.injEq,hc,false_and,decide_false] using h

theorem coreContact_internal_variableEnd (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (k : Fin 5) :
    S.coreContact M a ha (.inr (.inr (e,k))) (S.variableEndLabel M a f) =
      decide (f = e ∧ k = if S.connectorReverse M a e then 4 else 0) := by
  have h := S.coreContact_internal_variable hm hlevels a ha e k
    (S.incidenceVariable M f) (S.variablePortPathIndex M a f)
  change S.coreContact M a ha (.inr (.inr (e,k))) (S.variableEndLabel M a f) =
    decide (S.variableEndLabel M a f = S.variableEndLabel M a e ∧
      k = if S.connectorReverse M a e then 4 else 0) at h
  simpa only [(S.variableEndLabel_injective M a).eq_iff] using h

theorem coreContact_internal_clauseEnd (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (k : Fin 5) :
    S.coreContact M a ha (.inr (.inr (e,k))) (S.clauseEndLabel M a ha f) =
      decide (f = e ∧ k = if S.connectorReverse M a e then 0 else 4) := by
  have h := S.coreContact_internal_clause hm hlevels a ha e k (S.incidenceClause f)
    (S.clausePortPathIndex M a ha (S.incidenceClause f) (S.incidenceClausePort f))
  change S.coreContact M a ha (.inr (.inr (e,k))) (S.clauseEndLabel M a ha f) =
    decide (S.clauseEndLabel M a ha f = S.clauseEndLabel M a ha e ∧
      k = if S.connectorReverse M a e then 0 else 4) at h
  simpa only [(S.clauseEndLabel_injective M a ha).eq_iff] using h

theorem coreContact_internal_dummy (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (d : (S.normalized M).Dummy) :
    S.coreContact M a ha (.inr (.inr (e,k))) (S.dummyCoreLabel M a ha d) = false := by
  have h := S.coreContact_internal_clause hm hlevels a ha e k (finSumFinEquiv.symm d.val.1)
    (S.clausePortPathIndex M a ha (finSumFinEquiv.symm d.val.1) d.val.2)
  change S.coreContact M a ha (.inr (.inr (e,k))) (S.dummyCoreLabel M a ha d) =
    decide (S.dummyCoreLabel M a ha d = S.clauseEndLabel M a ha e ∧
      k = if S.connectorReverse M a e then 0 else 4) at h
  simpa only [Ne.symm (S.clauseEnd_ne_dummy M a ha e d),false_and,decide_false] using h

theorem coreContact_internals (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (k l : Fin 5) :
    S.coreContact M a ha (.inr (.inr (e,k))) (.inr (.inr (f,l))) =
      (decide (e = f) && CPGConnector.adjacent (internal (S.connectorReverse M a e) k)
        (internal (S.connectorReverse M a f) l)) := by
  by_cases hef : e = f
  · subst f
    by_cases hkl : k = l
    · subst l
      simp [coreContact,internal_adjacency]
    · have hn : (Sum.inr (Sum.inr (e,k)) : CorePathIndex nc no) ≠ .inr (.inr (e,l)) := by simp [hkl]
      simp only [coreContact,if_neg hn,corePath,decide_true,Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [checked_contact_iff _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
        ((S.connectorChain_valid hm hlevels a ha e).checked l)]
      exact (S.connectorChain M a ha e).contact_adjacency (S.connectorChain_valid hm hlevels a ha e) _ k l hkl
  · have h := S.coreContact_of_disjoint hm hlevels a ha (.inr (.inr (e,k))) (.inr (.inr (f,l)))
      (S.connectorChains_disjoint hm hlevels a ha e f hef k l)
    simpa only [hef,decide_false,Bool.false_and] using h

#print axioms coreContact_internal_variable
#print axioms coreContact_internal_clause
#print axioms coreContact_internal_variableEnd
#print axioms coreContact_internal_clauseEnd
#print axioms coreContact_internal_dummy
#print axioms coreContact_internals

end CPGBookOccurrenceLayout.Input

namespace CPGCoreVertexRelabel

theorem source_variable_adjacency : ∀ rev : Bool, ∀ k : Fin 5,
    CPGConnector.adjacent 0 (CPGConnectorChain.internal rev k) = decide (k = if rev then 4 else 0) := by decide

theorem source_clause_adjacency : ∀ rev : Bool, ∀ k : Fin 5,
    CPGConnector.adjacent 6 (CPGConnectorChain.internal rev k) = decide (k = if rev then 0 else 4) := by decide

#print axioms source_variable_adjacency
#print axioms source_clause_adjacency

end CPGCoreVertexRelabel
