import BookConnectorTailFreedom
import PlacedTemplateFreedom

/-! All distinct-node local paths are disjoint. An incidence connector can
meet only its selected terminal path at either local node. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGPlacedTemplateWindows CPGCoreTemplatePorts

variable {nv nc no : Nat}

theorem variableLocalPaths_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool)
    (v u : Fin no) (hne : v ≠ u) (w z : Fin 8) (q : Int × Int) :
    ¬(Trace (S.variableLocalPath M a v w) q ∧ Trace (S.variableLocalPath M a u z) q) :=
  S.placed_templates_disjoint hm hlevels (.inl v) (.inl u)
    (by intro he; exact hne (Sum.inl.inj he))
    (S.variableTemplateIndex M a v) (S.variableTemplateIndex M a u)
    (S.variableTemplate M a v).spatial (S.variableTemplate M a u).spatial _ _
    (getD_mem_paths _ (S.variablePathIndex M a v w))
    (getD_mem_paths _ (S.variablePathIndex M a u z)) q

theorem variable_clauseLocalPaths_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no) (c : Fin nc ⊕ Fin no) (w : Fin 8) (z : Fin 10) (q : Int × Int) :
    ¬(Trace (S.variableLocalPath M a v w) q ∧ Trace (S.clauseLocalPath M a ha c z) q) :=
  S.placed_templates_disjoint hm hlevels (.inl v) (.inr c) (by simp)
    (S.variableTemplateIndex M a v) (S.clauseTemplateIndex M a ha c)
    (S.variableTemplate M a v).spatial (S.clauseTemplate M a ha c).spatial _ _
    (getD_mem_paths _ (S.variablePathIndex M a v w))
    (getD_mem_paths _ (S.clausePathIndex M a ha c z)) q

theorem clauseLocalPaths_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c d : Fin nc ⊕ Fin no) (hne : c ≠ d) (w z : Fin 10) (q : Int × Int) :
    ¬(Trace (S.clauseLocalPath M a ha c w) q ∧ Trace (S.clauseLocalPath M a ha d z) q) :=
  S.placed_templates_disjoint hm hlevels (.inr c) (.inr d)
    (by intro he; exact hne (Sum.inr.inj he))
    (S.clauseTemplateIndex M a ha c) (S.clauseTemplateIndex M a ha d)
    (S.clauseTemplate M a ha c).spatial (S.clauseTemplate M a ha d).spatial _ _
    (getD_mem_paths _ (S.clausePathIndex M a ha c w))
    (getD_mem_paths _ (S.clausePathIndex M a ha d z)) q

theorem connector_variable_nonport_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (v : Fin no) (w : Fin 8)
    (hn : v = S.incidenceVariable M e →
      w.val ≠ term (S.variableTemplateIndex M a v) (S.variableStubSlot M a e)) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path k) q ∧ Trace (S.variableLocalPath M a v w) q) := by
  by_cases hv : v = S.incidenceVariable M e
  · subst v
    intro h
    exact hn rfl ((S.connector_variable_local_intersection hm hlevels a ha e k w q).mp h).2.1
  · exact S.connector_unrelated_template_disjoint hm hlevels a ha e (.inl v)
      (by intro he; exact hv (Sum.inl.inj he)) (by simp) k
      (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial _
      (getD_mem_paths _ (S.variablePathIndex M a v w)) q

theorem connector_clause_nonport_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (c : Fin nc ⊕ Fin no) (w : Fin 10)
    (hn : c = S.incidenceClause e →
      w.val ≠ term (S.clauseTemplateIndex M a ha c) (S.clauseStubSlot M a ha e)) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path k) q ∧ Trace (S.clauseLocalPath M a ha c w) q) := by
  by_cases hc : c = S.incidenceClause e
  · subst c
    intro h
    exact hn rfl ((S.connector_clause_local_intersection hm hlevels a ha e k w q).mp h).2.1
  · exact S.connector_unrelated_template_disjoint hm hlevels a ha e (.inr c)
      (by simp) (by intro he; exact hc (Sum.inr.inj he)) k
      (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial _
      (getD_mem_paths _ (S.clausePathIndex M a ha c w)) q

#print axioms variableLocalPaths_disjoint
#print axioms variable_clauseLocalPaths_disjoint
#print axioms clauseLocalPaths_disjoint
#print axioms connector_variable_nonport_disjoint
#print axioms connector_clause_nonport_disjoint

end CPGBookOccurrenceLayout.Input
