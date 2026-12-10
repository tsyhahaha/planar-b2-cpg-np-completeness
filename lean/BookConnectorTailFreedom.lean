import BookConnectorTemplateContacts
import BookConnectorSeparation

/-! Actual connector attachment tails avoid every local template, including
their own two incident nodes. Combined with the previous all-chain separation,
this covers all path families intended for the core. It does not assemble the
core certificate or establish any complexity theorem. -/

set_option autoImplicit false

namespace CPGConnectorChain.Data
open CPGCoordinateCertificate CPGVariableCyclePaths CPGSegmentDirections

theorem tail_on_path (C : CPGConnectorChain.Data) (i : Fin 5) : Trace (C.path i) (C.tail i) := by
  refine ⟨(C.node i.castSucc,C.tail i),?_,?_⟩
  · simp [path,segments]
  · simp [onBox]

theorem tail_ne_node (C : CPGConnectorChain.Data) (h : C.Valid) (i : Fin 5) :
    C.tail i ≠ C.node i.castSucc := by
  have hc := (pathCheck_three _ _ _).mp (h.checked i)
  exact (axial_properties _ _ hc.2.1).1.symm

theorem tail_ne_next (C : CPGConnectorChain.Data) (h : C.Valid) (i : Fin 5) :
    C.tail i ≠ C.node ⟨i.val+1,by omega⟩ := by
  intro he
  obtain ⟨hab,hbc,hit⟩ := (pathCheck_three _ _ _).mp (h.checked i)
  apply C.tail_ne_node h i
  apply (intersection_point_iff _ _ hab hbc _ hit _).mp
  constructor
  · rw [he]
    simp [onBox]
  · simp [onBox]

#print axioms tail_on_path
#print axioms tail_ne_node
#print axioms tail_ne_next

end CPGConnectorChain.Data

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGConnectorChain CPGPlacedTemplateWindows

variable {nv nc no : Nat}

theorem connector_tail_free_own_variable (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 8) :
    ¬Trace (S.variableLocalPath M a (S.incidenceVariable M e) w)
      ((S.connectorChain M a ha e).tail k) := by
  intro ht
  obtain ⟨hk,_,hp⟩ := (S.connector_variable_local_intersection hm hlevels a ha e k w _).mp
    ⟨(S.connectorChain M a ha e).tail_on_path k,ht⟩
  have he := S.connectorChain_endpoints M a ha e
  have hc := S.connectorChain_valid hm hlevels a ha e
  cases hr : S.connectorReverse M a e
  · simp only [hr,Bool.false_eq_true,if_false] at hk he
    subst k
    exact (S.connectorChain M a ha e).tail_ne_node hc 0 (hp.trans he.1.symm)
  · simp only [hr,if_true] at hk he
    subst k
    exact (S.connectorChain M a ha e).tail_ne_next hc 4 (hp.trans he.2.symm)

theorem connector_tail_free_own_clause (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 10) :
    ¬Trace (S.clauseLocalPath M a ha (S.incidenceClause e) w)
      ((S.connectorChain M a ha e).tail k) := by
  intro ht
  obtain ⟨hk,_,hp⟩ := (S.connector_clause_local_intersection hm hlevels a ha e k w _).mp
    ⟨(S.connectorChain M a ha e).tail_on_path k,ht⟩
  have he := S.connectorChain_endpoints M a ha e
  have hc := S.connectorChain_valid hm hlevels a ha e
  cases hr : S.connectorReverse M a e
  · simp only [hr,Bool.false_eq_true,if_false] at hk he
    subst k
    exact (S.connectorChain M a ha e).tail_ne_next hc 4 (hp.trans he.2.symm)
  · simp only [hr,if_true] at hk he
    subst k
    exact (S.connectorChain M a ha e).tail_ne_node hc 0 (hp.trans he.1.symm)

theorem connector_tail_free_variables (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (v : Fin no) (w : Fin 8) :
    ¬Trace (S.variableLocalPath M a v w) ((S.connectorChain M a ha e).tail k) := by
  by_cases hv : v = S.incidenceVariable M e
  · subst v
    exact S.connector_tail_free_own_variable hm hlevels a ha e k w
  · intro ht
    exact S.connector_unrelated_template_disjoint hm hlevels a ha e (.inl v)
      (by intro hh; exact hv (Sum.inl.inj hh)) (by simp) k
      (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial _
      (getD_mem_paths _ (S.variablePathIndex M a v w)) _
      ⟨(S.connectorChain M a ha e).tail_on_path k,ht⟩

theorem connector_tail_free_clauses (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (c : Fin nc ⊕ Fin no) (w : Fin 10) :
    ¬Trace (S.clauseLocalPath M a ha c w) ((S.connectorChain M a ha e).tail k) := by
  by_cases hv : c = S.incidenceClause e
  · subst c
    exact S.connector_tail_free_own_clause hm hlevels a ha e k w
  · intro ht
    exact S.connector_unrelated_template_disjoint hm hlevels a ha e (.inr c)
      (by simp) (by intro hh; exact hv (Sum.inr.inj hh)) k
      (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial _
      (getD_mem_paths _ (S.clausePathIndex M a ha c w)) _
      ⟨(S.connectorChain M a ha e).tail_on_path k,ht⟩

#print axioms connector_tail_free_own_variable
#print axioms connector_tail_free_own_clause
#print axioms connector_tail_free_variables
#print axioms connector_tail_free_clauses

end CPGBookOccurrenceLayout.Input
