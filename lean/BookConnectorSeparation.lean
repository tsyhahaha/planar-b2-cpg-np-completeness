import BookConnectorPortStubs
import LocalStubSeparation

/-! Actual distinct incidence connectors are completely disjoint, even
when their corridors share a node window. Their internal free tails are
therefore free relative to every other connector path. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGCoreTemplateSymmetry
open CPGConnectorChain CPGVariableCyclePaths CPGIntegerRouteClearance

variable {nv nc no : Nat}

theorem variable_stubs_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (hv : S.incidenceVariable M e = S.incidenceVariable M f)
    (q : Int × Int) : ¬(Trace (S.variableStub M a ha e) q ∧ Trace (S.variableStub M a ha f) q) := by
  have hjk : variableIndex e ≠ variableIndex f := by
    intro he
    apply hne
    calc
      e = S.atVariable M (S.incidenceVariable M e) (variableIndex e) := (S.atVariable_index M e).symm
      _ = S.atVariable M (S.incidenceVariable M f) (variableIndex f) := by rw [hv,he]
      _ = f := S.atVariable_index M f
  let c := S.variableTemplate M a (S.incidenceVariable M e)
  have heallow := S.variableStubMode_allowed M a ha e
  have hfallow := S.variableStubMode_allowed M a ha f
  simp only [variableValue] at heallow hfallow
  simp only [←hv] at hfallow
  rintro ⟨he,hf⟩
  rw [S.variableStub_finite hm hlevels a ha e] at he
  rw [S.variableStub_finite hm hlevels a ha f] at hf
  simp only [←hv] at hf
  exact CPGLocalConnectorStubs.placed_stubs_disjoint 10000
    ((S.layout M).copyPoint (S.incidenceVariable M e)) ⟨c.template.val,by omega⟩ c.spatial
    (permutation c.matching (variableIndex e)) (permutation c.matching (variableIndex f))
    (S.variableStubMode M a ha e) (S.variableStubMode M a ha f)
    (fun h => hjk (matching_injective c.matching h)) heallow hfallow q ⟨he,hf⟩

theorem clause_stubs_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (hc : S.incidenceClause e = S.incidenceClause f)
    (q : Int × Int) : ¬(Trace (S.clauseStub M a ha e) q ∧ Trace (S.clauseStub M a ha f) q) := by
  have hjk : S.incidenceClausePort e ≠ S.incidenceClausePort f := by
    intro he
    apply hne
    apply Incidence.index.injective
    apply (S.normalized M).clause_slots
    apply Prod.ext
    · change (S.normalized M).clause (Incidence.index e) = (S.normalized M).clause (Incidence.index f)
      rw [S.incidence_clause_matches,S.incidence_clause_matches,hc]
    · simpa only [S.incidence_clause_port_matches] using he
  let c := S.clauseTemplate M a ha (S.incidenceClause e)
  have heallow := S.clauseStubMode_allowed M a ha e
  have hfallow := S.clauseStubMode_allowed M a ha f
  simp only [clauseValue] at heallow hfallow
  simp only [←hc] at hfallow
  rintro ⟨he,hf⟩
  rw [S.clauseStub_finite hm hlevels a ha e] at he
  rw [S.clauseStub_finite hm hlevels a ha f] at hf
  simp only [←hc] at hf
  exact CPGLocalConnectorStubs.placed_stubs_disjoint 10000 (S.clauseLocation M (S.incidenceClause e))
    ⟨c.template.val+4,by omega⟩ c.spatial
    (permutation c.matching (S.incidenceClausePort e)) (permutation c.matching (S.incidenceClausePort f))
    (S.clauseStubMode M a ha e) (S.clauseStubMode M a ha f)
    (fun h => hjk (matching_injective c.matching h)) heallow hfallow q ⟨he,hf⟩

theorem connectorChains_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (i j : Fin 5) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path i) q ∧ Trace ((S.connectorChain M a ha f).path j) q) := by
  rintro ⟨he,hf⟩
  obtain ⟨p,hp,hpq⟩ := S.connectorChains_meet hm hlevels a ha e f hne i j q he hf
  rcases hp with ⟨hv,rfl⟩|⟨hc,rfl⟩
  · have he' := ((S.connector_variable_window hm hlevels a ha e i q hpq).1.mp he).2
    have hqf : NearPoint 10000 21 ((S.layout M).copyPoint (S.incidenceVariable M f)) q := by
      simpa only [←hv] using hpq
    have hf' := ((S.connector_variable_window hm hlevels a ha f j q hqf).1.mp hf).2
    exact S.variable_stubs_disjoint hm hlevels a ha e f hne hv q ⟨he',hf'⟩
  · have he' := ((S.connector_clause_window hm hlevels a ha e i q hpq).1.mp he).2
    have hqf : NearPoint 10000 21 (S.clauseLocation M (S.incidenceClause f)) q := by
      simpa only [←hc] using hpq
    have hf' := ((S.connector_clause_window hm hlevels a ha f j q hqf).1.mp hf).2
    exact S.clause_stubs_disjoint hm hlevels a ha e f hne hc q ⟨he',hf'⟩

theorem connector_tail_free_among_chains (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (i j : Fin 5) (hne : e ≠ f ∨ i ≠ j) :
    ¬Trace ((S.connectorChain M a ha f).path j) ((S.connectorChain M a ha e).tail i) := by
  by_cases hef : e = f
  · subst f
    exact (S.connectorChain_valid hm hlevels a ha e).free i j (hne.resolve_left (by simp))
  · intro h
    have hi : Trace ((S.connectorChain M a ha e).path i) ((S.connectorChain M a ha e).tail i) := by
      refine ⟨((S.connectorChain M a ha e).node i.castSucc,(S.connectorChain M a ha e).tail i),?_,?_⟩
      · simp [Data.path,segments]
      · simp [CPGSegmentDirections.onBox]
    exact S.connectorChains_disjoint hm hlevels a ha e f hef i j _ ⟨hi,h⟩

#print axioms variable_stubs_disjoint
#print axioms clause_stubs_disjoint
#print axioms connectorChains_disjoint
#print axioms connector_tail_free_among_chains

end CPGBookOccurrenceLayout.Input
