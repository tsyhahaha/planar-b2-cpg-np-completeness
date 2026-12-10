import BookEndpointAdjacency

/-! Every pair of original seven-vertex connector vertices has exactly the
intended adjacency, even when the geometric route is traversed in reverse.
Terminal vertices are their actual local-template paths. -/

set_option autoImplicit false

namespace CPGCoreVertexRelabel

theorem connector_vertex_cases (j : Fin 7) : j = 0 ∨ j = 6 ∨ 0 < j.val ∧ j.val < 6 := by
  by_cases h0 : j.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h6 : j.val = 6
    · exact Or.inr (Or.inl (Fin.ext h6))
    · exact Or.inr (Or.inr (by have := j.isLt; omega))

end CPGCoreVertexRelabel

namespace CPGBookOccurrenceLayout.Input
open CPGCoreVertexRelabel CPGConnectorChain

variable {nv nc no : Nat}

theorem connectorCoreLabel_zero (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : S.connectorCoreLabel M a ha (Incidence.index e,0) = S.variableEndLabel M a e := by
  simp [connectorCoreLabel]

theorem connectorCoreLabel_six (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : S.connectorCoreLabel M a ha (Incidence.index e,6) = S.clauseEndLabel M a ha e := by
  simp [connectorCoreLabel]

theorem connectorCoreLabel_internal (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (j : Fin 7) (hj : 0 < j.val ∧ j.val < 6) :
    S.connectorCoreLabel M a ha (Incidence.index e,j) =
      .inr (.inr (e,internalIndex (S.connectorReverse M a e) j hj)) := by
  have h0 : j.val ≠ 0 := by omega
  have h6 : j.val ≠ 6 := by omega
  simp [connectorCoreLabel,h0,h6]

theorem coreContact_mixedEnds (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) :
    S.coreContact M a ha (S.variableEndLabel M a e) (S.clauseEndLabel M a ha f) = false :=
  S.coreContact_variable_clause hm hlevels a ha _ _ _ _

theorem coreContact_zero_connector (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (j : Fin 7) :
    S.coreContact M a ha (S.variableEndLabel M a e) (S.connectorCoreLabel M a ha (Incidence.index f,j)) =
      (decide (e = f) && CPGConnector.adjacent 0 j) := by
  rcases connector_vertex_cases j with rfl|rfl|hj
  · rw [S.connectorCoreLabel_zero,S.coreContact_variableEnds hm hlevels a ha]
    simp [CPGConnector.adjacent]
  · rw [S.connectorCoreLabel_six,S.coreContact_mixedEnds hm hlevels a ha]
    simp [CPGConnector.adjacent]
  · rw [S.connectorCoreLabel_internal M a ha f j hj,S.coreContact_symmetric hm hlevels a ha,
      S.coreContact_internal_variableEnd hm hlevels a ha]
    have h := source_variable_adjacency (S.connectorReverse M a f) (internalIndex (S.connectorReverse M a f) j hj)
    rw [internalIndex_correct] at h
    rw [h]
    simp only [Bool.decide_and]

theorem coreContact_six_connector (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (j : Fin 7) :
    S.coreContact M a ha (S.clauseEndLabel M a ha e) (S.connectorCoreLabel M a ha (Incidence.index f,j)) =
      (decide (e = f) && CPGConnector.adjacent 6 j) := by
  rcases connector_vertex_cases j with rfl|rfl|hj
  · rw [S.connectorCoreLabel_zero,S.coreContact_symmetric hm hlevels a ha,S.coreContact_mixedEnds hm hlevels a ha]
    simp [CPGConnector.adjacent]
  · rw [S.connectorCoreLabel_six]
    have h := S.coreContact_clausePorts hm hlevels a ha
      (S.incidenceClause e,S.incidenceClausePort e) (S.incidenceClause f,S.incidenceClausePort f)
    change S.coreContact M a ha (S.clauseEndLabel M a ha e) (S.clauseEndLabel M a ha f) = false at h
    rw [h]
    simp [CPGConnector.adjacent]
  · rw [S.connectorCoreLabel_internal M a ha f j hj,S.coreContact_symmetric hm hlevels a ha,
      S.coreContact_internal_clauseEnd hm hlevels a ha]
    have h := source_clause_adjacency (S.connectorReverse M a f) (internalIndex (S.connectorReverse M a f) j hj)
    rw [internalIndex_correct] at h
    rw [h]
    simp only [Bool.decide_and]

theorem coreContact_source_connectors (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (i j : Fin 7) :
    S.coreContact M a ha (S.connectorCoreLabel M a ha (Incidence.index e,i))
      (S.connectorCoreLabel M a ha (Incidence.index f,j)) =
      (decide (e = f) && CPGConnector.adjacent i j) := by
  rcases connector_vertex_cases i with rfl|rfl|hi
  · rw [S.connectorCoreLabel_zero]
    exact S.coreContact_zero_connector hm hlevels a ha e f j
  · rw [S.connectorCoreLabel_six]
    exact S.coreContact_six_connector hm hlevels a ha e f j
  · rcases connector_vertex_cases j with rfl|rfl|hj
    · rw [S.connectorCoreLabel_zero,S.coreContact_symmetric hm hlevels a ha,
        S.coreContact_zero_connector hm hlevels a ha]
      simp [CPGConnector.adjacent,eq_comm,or_comm]
    · rw [S.connectorCoreLabel_six,S.coreContact_symmetric hm hlevels a ha,
        S.coreContact_six_connector hm hlevels a ha]
      simp [CPGConnector.adjacent,eq_comm,or_comm]
    · rw [S.connectorCoreLabel_internal M a ha e i hi,S.connectorCoreLabel_internal M a ha f j hj,
        S.coreContact_internals hm hlevels a ha,internalIndex_correct,internalIndex_correct]

#print axioms connectorCoreLabel_internal
#print axioms coreContact_zero_connector
#print axioms coreContact_six_connector
#print axioms coreContact_source_connectors

end CPGBookOccurrenceLayout.Input
