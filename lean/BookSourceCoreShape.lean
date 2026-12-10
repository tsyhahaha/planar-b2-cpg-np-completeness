import BookSourceConnectorShape
import BookCoreAttachmentMap

/-! Complete graph-shape proof for the original normalized SAT instance.
All source vertex classes and their attachment requirements are retained.
This constructs the actual CoreCertificate and applies the existing positive
attachment theorem. Planarity and machine complexity remain separate. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoreVertexRelabel CPGCoordinateCertificate

variable {nv nc no : Nat}

theorem coreContact_internal_variableCore (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (v : Fin no × Fin 5) :
    S.coreContact M a ha (.inr (.inr (e,k))) (S.variableCoreLabel M a v) = false := by
  have h := S.coreContact_internal_variable hm hlevels a ha e k v.1
    (wheelIndex (S.variableTemplate M a v.1).portMap v.2)
  change S.coreContact M a ha (.inr (.inr (e,k))) (S.variableCoreLabel M a v) =
    decide (S.variableCoreLabel M a v = S.variableEndLabel M a e ∧
      k = if S.connectorReverse M a e then 4 else 0) at h
  simpa only [S.variableCore_ne_end M a v e,false_and,decide_false] using h

theorem coreContact_internal_clauseCore (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (c : Fin (nc+no) × Fin 7) :
    S.coreContact M a ha (.inr (.inr (e,k))) (S.clauseCoreLabel M a ha c) = false := by
  have h := S.coreContact_internal_clause hm hlevels a ha e k (finSumFinEquiv.symm c.1)
    (clauseIndex (S.clauseTemplate M a ha (finSumFinEquiv.symm c.1)).matching c.2)
  change S.coreContact M a ha (.inr (.inr (e,k))) (S.clauseCoreLabel M a ha c) =
    decide (S.clauseCoreLabel M a ha c = S.clauseEndLabel M a ha e ∧
      k = if S.connectorReverse M a e then 0 else 4) at h
  have hn : S.clauseCoreLabel M a ha c ≠ S.clauseEndLabel M a ha e := S.clauseCore_ne_port M a ha c _
  simpa only [hn,false_and,decide_false] using h

theorem coreContact_variableCore_connector (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no × Fin 5) (e : Incidence no) (j : Fin 7) :
    S.coreContact M a ha (S.variableCoreLabel M a v) (S.connectorCoreLabel M a ha (Incidence.index e,j)) =
      (S.normalized M).connectorVariable (Incidence.index e,j) v := by
  rcases connector_vertex_cases j with rfl|rfl|hj
  · rw [S.connectorCoreLabel_zero,S.coreContact_variableCore_end hm hlevels a ha]
    simp [CPGSATCore.Instance.connectorVariable,S.incidence_variable_matches,S.incidence_variable_port_matches,eq_comm]
  · rw [S.connectorCoreLabel_six]
    have h : S.coreContact M a ha (S.variableCoreLabel M a v) (S.clauseEndLabel M a ha e) = false :=
      S.coreContact_variable_clause hm hlevels a ha _ _ _ _
    rw [h]
    simp [CPGSATCore.Instance.connectorVariable]
  · rw [S.connectorCoreLabel_internal M a ha e j hj,S.coreContact_symmetric hm hlevels a ha,
      S.coreContact_internal_variableCore hm hlevels a ha]
    have h0 : j ≠ 0 := by intro he; have hv := congrArg Fin.val he; simp only [Fin.val_zero] at hv; omega
    simp [CPGSATCore.Instance.connectorVariable,h0]

theorem coreContact_clauseCore_connector (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (e : Incidence no) (j : Fin 7) :
    S.coreContact M a ha (S.clauseCoreLabel M a ha c) (S.connectorCoreLabel M a ha (Incidence.index e,j)) =
      (S.normalized M).connectorClause (Incidence.index e,j) c := by
  rcases connector_vertex_cases j with rfl|rfl|hj
  · rw [S.connectorCoreLabel_zero,S.coreContact_symmetric hm hlevels a ha]
    have h : S.coreContact M a ha (S.variableEndLabel M a e) (S.clauseCoreLabel M a ha c) = false :=
      S.coreContact_variable_clause hm hlevels a ha _ _ _ _
    rw [h]
    simp [CPGSATCore.Instance.connectorClause]
  · rw [S.connectorCoreLabel_six]
    change S.coreContact M a ha (S.clauseCoreLabel M a ha c)
      (S.clausePortLabel M a ha (S.incidenceClause e,S.incidenceClausePort e)) = _
    rw [S.coreContact_clauseCore_port hm hlevels a ha]
    simp [CPGSATCore.Instance.connectorClause,S.incidence_clause_matches,S.incidence_clause_port_matches,
      finSumFinEquiv.symm_apply_eq,eq_comm]
  · rw [S.connectorCoreLabel_internal M a ha e j hj,S.coreContact_symmetric hm hlevels a ha,
      S.coreContact_internal_clauseCore hm hlevels a ha]
    have h6 : j ≠ 6 := by intro he; have hv := congrArg Fin.val he; change j.val = 6 at hv; omega
    simp [CPGSATCore.Instance.connectorClause,h6]

theorem coreContact_connector_dummy (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (j : Fin 7) (d : (S.normalized M).Dummy) :
    S.coreContact M a ha (S.connectorCoreLabel M a ha (Incidence.index e,j)) (S.dummyCoreLabel M a ha d) = false := by
  rcases connector_vertex_cases j with rfl|rfl|hj
  · rw [S.connectorCoreLabel_zero]
    exact S.coreContact_variable_clause hm hlevels a ha _ _ _ _
  · rw [S.connectorCoreLabel_six]
    exact S.coreContact_clausePorts hm hlevels a ha _ _
  · rw [S.connectorCoreLabel_internal M a ha e j hj]
    exact S.coreContact_internal_dummy hm hlevels a ha e _ d

theorem coreContact_clauseCore_dummy (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (d : (S.normalized M).Dummy) :
    S.coreContact M a ha (S.clauseCoreLabel M a ha c) (S.dummyCoreLabel M a ha d) =
      (S.normalized M).terminatorClause d c := by
  change S.coreContact M a ha (S.clauseCoreLabel M a ha c)
    (S.clausePortLabel M a ha (finSumFinEquiv.symm d.val.1,d.val.2)) = _
  rw [S.coreContact_clauseCore_port hm hlevels a ha]
  simp [CPGSATCore.Instance.terminatorClause,finSumFinEquiv.symm.injective.eq_iff,eq_comm]

theorem coreEmbedding_shape (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : (S.normalized M).Vertex) :
    S.coreContact M a ha (S.coreEmbedding M a ha x) (S.coreEmbedding M a ha y) = (S.normalized M).adj x y := by
  rcases x with v|c|r|d <;> rcases y with u|b|s|f
  all_goals simp only [coreEmbedding,CPGSATCore.Instance.adj]
  · exact S.coreContact_variableCores hm hlevels a ha v u
  · exact S.coreContact_variable_clause hm hlevels a ha _ _ _ _
  · simpa only [Equiv.apply_symm_apply] using
      S.coreContact_variableCore_connector hm hlevels a ha v (Incidence.index.symm s.1) s.2
  · exact S.coreContact_variable_clause hm hlevels a ha _ _ _ _
  · rw [S.coreContact_symmetric hm hlevels a ha]
    exact S.coreContact_variable_clause hm hlevels a ha _ _ _ _
  · exact S.coreContact_clauseCores hm hlevels a ha c b
  · simpa only [Equiv.apply_symm_apply] using
      S.coreContact_clauseCore_connector hm hlevels a ha c (Incidence.index.symm s.1) s.2
  · exact S.coreContact_clauseCore_dummy hm hlevels a ha c f
  · rw [S.coreContact_symmetric hm hlevels a ha]
    simpa only [Equiv.apply_symm_apply] using
      S.coreContact_variableCore_connector hm hlevels a ha u (Incidence.index.symm r.1) r.2
  · rw [S.coreContact_symmetric hm hlevels a ha]
    simpa only [Equiv.apply_symm_apply] using
      S.coreContact_clauseCore_connector hm hlevels a ha b (Incidence.index.symm r.1) r.2
  · simpa only [Equiv.apply_symm_apply,Incidence.index.symm.injective.eq_iff] using
      S.coreContact_source_connectors hm hlevels a ha (Incidence.index.symm r.1) (Incidence.index.symm s.1) r.2 s.2
  · simpa only [Equiv.apply_symm_apply] using
      S.coreContact_connector_dummy hm hlevels a ha (Incidence.index.symm r.1) r.2 f
  · rw [S.coreContact_symmetric hm hlevels a ha]
    exact S.coreContact_variable_clause hm hlevels a ha _ _ _ _
  · rw [S.coreContact_symmetric hm hlevels a ha]
    exact S.coreContact_clauseCore_dummy hm hlevels a ha b d
  · rw [S.coreContact_symmetric hm hlevels a ha]
    simpa only [Equiv.apply_symm_apply] using
      S.coreContact_connector_dummy hm hlevels a ha (Incidence.index.symm s.1) s.2 d
  · exact S.coreContact_clausePorts hm hlevels a ha _ _

theorem coreCertificate_shape (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : (S.normalized M).Vertex) :
    drawingAdj (S.coreList M a ha).length (contactEdges (S.coreList M a ha))
      (S.coreCertificateEmbed M a ha x) (S.coreCertificateEmbed M a ha y) = (S.normalized M).adj x y := by
  simp only [coreCertificateEmbed]
  rw [S.coreList_shape_labels hm hlevels a ha]
  exact S.coreEmbedding_shape hm hlevels a ha x y

noncomputable def coreCertificate (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    CPGSATCore.CoreCertificate (S.normalized M) :=
  S.coreCertificateOfShape hm hlevels a ha (S.coreCertificate_shape hm hlevels a ha)

theorem exists_full_B2_of_assignment (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    ∃ D : CPGSATCore.FullDrawing (S.normalized M), ∀ v, (D.representation.path v).segments ≤ 3 :=
  (S.coreCertificate hm hlevels a ha).exists_full_B2

#print axioms coreContact_variableCore_connector
#print axioms coreContact_clauseCore_connector
#print axioms coreContact_connector_dummy
#print axioms coreContact_clauseCore_dummy
#print axioms coreEmbedding_shape
#print axioms coreCertificate_shape
#print axioms coreCertificate
#print axioms exists_full_B2_of_assignment

end CPGBookOccurrenceLayout.Input
