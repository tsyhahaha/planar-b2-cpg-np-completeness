import BookLocalPaths

/-! Exact contacts and Boolean pair safety between every actual connector
path and every local path at its variable/clause node. Local port indices
are those of the actual selected template, not a surrogate gadget. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGCoreTemplateSymmetry
open CPGPlacedTemplateWindows CPGConnectorChain CPGVariableCyclePaths

variable {nv nc no : Nat}

def variableStubSlot (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) : Fin 3 :=
  permutation (S.variableTemplate M a (S.incidenceVariable M e)).matching (variableIndex e)

def clauseStubSlot (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Fin 3 :=
  permutation (S.clauseTemplate M a ha (S.incidenceClause e)).matching (S.incidenceClausePort e)

theorem variable_mode_ok (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : S.variableStubMode M a ha e = 0 ∨
      value (S.variableTemplateIndex M a (S.incidenceVariable M e)) (S.variableStubSlot M a e) = true := by
  simpa only [variableValue,variableTemplateIndex,variableStubSlot] using S.variableStubMode_allowed M a ha e

theorem clause_mode_ok (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : S.clauseStubMode M a ha e = 0 ∨
      value (S.clauseTemplateIndex M a ha (S.incidenceClause e)) (S.clauseStubSlot M a ha e) = true := by
  simpa only [clauseValue,clauseTemplateIndex,clauseStubSlot] using S.clauseStubMode_allowed M a ha e

theorem variable_finite_view (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    WindowView (S.connectorChain M a ha e)
      ((frame 10000 ((S.layout M).copyPoint (S.incidenceVariable M e))).point
        (tip (S.variableTemplateIndex M a (S.incidenceVariable M e)) (S.variableStubSlot M a e)
          (S.variableTemplate M a (S.incidenceVariable M e)).spatial))
      (if S.connectorReverse M a e then 4 else 0)
      (placedPath 10000 ((S.layout M).copyPoint (S.incidenceVariable M e))
        (CPGLocalConnectorStubs.stub (S.variableTemplateIndex M a (S.incidenceVariable M e))
          (S.variableStubSlot M a e) (S.variableTemplate M a (S.incidenceVariable M e)).spatial
          (S.variableStubMode M a ha e))) := by
  have h := S.variable_window_view hm hlevels a ha e
  rw [S.variableStub_finite hm hlevels a ha e] at h
  simpa only [variableTemplateIndex,variableStubSlot,variableTip,placedTip,frame,Frame.point,signed,
    Bool.false_eq_true,if_false] using h

theorem clause_finite_view (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    WindowView (S.connectorChain M a ha e)
      ((frame 10000 (S.clauseLocation M (S.incidenceClause e))).point
        (tip (S.clauseTemplateIndex M a ha (S.incidenceClause e)) (S.clauseStubSlot M a ha e)
          (S.clauseTemplate M a ha (S.incidenceClause e)).spatial))
      (if S.connectorReverse M a e then 0 else 4)
      (placedPath 10000 (S.clauseLocation M (S.incidenceClause e))
        (CPGLocalConnectorStubs.stub (S.clauseTemplateIndex M a ha (S.incidenceClause e))
          (S.clauseStubSlot M a ha e) (S.clauseTemplate M a ha (S.incidenceClause e)).spatial
          (S.clauseStubMode M a ha e))) := by
  have h := S.clause_window_view hm hlevels a ha e
  rw [S.clauseStub_finite hm hlevels a ha e] at h
  simpa only [clauseTemplateIndex,clauseStubSlot,clauseTip,placedTip,frame,Frame.point,signed,
    Bool.false_eq_true,if_false] using h

theorem connector_variable_local_intersection (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 8) (q : Int × Int) :
    (Trace ((S.connectorChain M a ha e).path k) q ∧
      Trace (S.variableLocalPath M a (S.incidenceVariable M e) w) q) ↔
      k = (if S.connectorReverse M a e then 4 else 0) ∧
      w.val = term (S.variableTemplateIndex M a (S.incidenceVariable M e)) (S.variableStubSlot M a e) ∧
      q = S.variableTip M a e := by
  simpa only [variableLocalPath,variablePathIndex,variableTemplateIndex,variableStubSlot,variableTip,
    placedTip,frame,Frame.point,signed,Bool.false_eq_true,if_false] using
    WindowView.template_intersection 10000 ((S.layout M).copyPoint (S.incidenceVariable M e)) _ _ _ _
      (S.variable_mode_ok M a ha e) (S.variable_finite_view hm hlevels a ha e)
      k (S.variablePathIndex M a (S.incidenceVariable M e) w) q

theorem connector_clause_local_intersection (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 10) (q : Int × Int) :
    (Trace ((S.connectorChain M a ha e).path k) q ∧
      Trace (S.clauseLocalPath M a ha (S.incidenceClause e) w) q) ↔
      k = (if S.connectorReverse M a e then 0 else 4) ∧
      w.val = term (S.clauseTemplateIndex M a ha (S.incidenceClause e)) (S.clauseStubSlot M a ha e) ∧
      q = S.clauseTip M a ha e := by
  simpa only [clauseLocalPath,clausePathIndex,clauseTemplateIndex,clauseStubSlot,clauseTip,
    placedTip,frame,Frame.point,signed,Bool.false_eq_true,if_false] using
    WindowView.template_intersection 10000 (S.clauseLocation M (S.incidenceClause e)) _ _ _ _
      (S.clause_mode_ok M a ha e) (S.clause_finite_view hm hlevels a ha e)
      k (S.clausePathIndex M a ha (S.incidenceClause e) w) q

theorem connector_variable_local_pair (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 8) :
    pairSafe ((S.connectorChain M a ha e).path k) (S.variableLocalPath M a (S.incidenceVariable M e) w) = true ∧
    contact ((S.connectorChain M a ha e).path k) (S.variableLocalPath M a (S.incidenceVariable M e) w) =
      decide (k = (if S.connectorReverse M a e then 4 else 0) ∧
        w.val = term (S.variableTemplateIndex M a (S.incidenceVariable M e)) (S.variableStubSlot M a e)) := by
  exact ⟨WindowView.template_pairSafe 10000 _ _ _ _ _ (S.variable_mode_ok M a ha e)
    (S.variable_finite_view hm hlevels a ha e) (S.connectorChain_valid hm hlevels a ha e) k
    (S.variablePathIndex M a (S.incidenceVariable M e) w),
    WindowView.template_contact 10000 _ _ _ _ _ (S.variable_mode_ok M a ha e)
    (S.variable_finite_view hm hlevels a ha e) (S.connectorChain_valid hm hlevels a ha e) k
    (S.variablePathIndex M a (S.incidenceVariable M e) w)⟩

theorem connector_clause_local_pair (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (w : Fin 10) :
    pairSafe ((S.connectorChain M a ha e).path k) (S.clauseLocalPath M a ha (S.incidenceClause e) w) = true ∧
    contact ((S.connectorChain M a ha e).path k) (S.clauseLocalPath M a ha (S.incidenceClause e) w) =
      decide (k = (if S.connectorReverse M a e then 0 else 4) ∧
        w.val = term (S.clauseTemplateIndex M a ha (S.incidenceClause e)) (S.clauseStubSlot M a ha e)) := by
  exact ⟨WindowView.template_pairSafe 10000 _ _ _ _ _ (S.clause_mode_ok M a ha e)
    (S.clause_finite_view hm hlevels a ha e) (S.connectorChain_valid hm hlevels a ha e) k
    (S.clausePathIndex M a ha (S.incidenceClause e) w),
    WindowView.template_contact 10000 _ _ _ _ _ (S.clause_mode_ok M a ha e)
    (S.clause_finite_view hm hlevels a ha e) (S.connectorChain_valid hm hlevels a ha e) k
    (S.clausePathIndex M a ha (S.incidenceClause e) w)⟩

#print axioms variable_finite_view
#print axioms clause_finite_view
#print axioms connector_variable_local_intersection
#print axioms connector_clause_local_intersection
#print axioms connector_variable_local_pair
#print axioms connector_clause_local_pair

end CPGBookOccurrenceLayout.Input
