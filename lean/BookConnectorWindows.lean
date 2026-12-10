import ConnectorWindowTransport
import BookConnectorChains

/-! Exact near-node trace and endpoint ownership for every actual connector.
These short views still need to be identified with the selected finite port
stub configurations before assembling the whole core certificate. -/

set_option autoImplicit false

namespace CPGIntegerRouteClearance

theorem near_common_center {K R T : Int} (p a q : Int × Int)
    (ha : NearPoint K R p a) (hq : NearPoint K T p q) : NearPoint 1 (R+T) a q := by
  unfold NearPoint at ha hq ⊢
  omega

end CPGIntegerRouteClearance

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGConnectorChain CPGIntegerRouteClearance

variable {nv nc no : Nat}

def variableStub (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Path :=
  (S.routeForm M e).startStub 10000 (S.variableTip M a e) (S.clauseTip M a ha e)
    (S.connectorReverse M a e)

def clauseStub (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Path :=
  (S.routeForm M e).finishStub 10000 (S.variableTip M a e) (S.clauseTip M a ha e)
    (S.connectorReverse M a e)

theorem variable_window_view (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    WindowView (S.connectorChain M a ha e) (S.variableTip M a e)
      (if S.connectorReverse M a e then 4 else 0) (S.variableStub M a ha e) := by
  simpa only [connectorChain,variableStub] using
    (S.routeForm M e).connector_start_view (S.routeForm_valid hm hlevels e)
      (by decide : (0:Int) ≤ 20) (by decide) _ _
      (by simpa only [S.routeForm_start] using S.variableTip_near M a e)
      (by simpa only [S.routeForm_finish] using S.clauseTip_near M a ha e) (S.connectorReverse M a e)

theorem clause_window_view (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    WindowView (S.connectorChain M a ha e) (S.clauseTip M a ha e)
      (if S.connectorReverse M a e then 0 else 4) (S.clauseStub M a ha e) := by
  simpa only [connectorChain,clauseStub] using
    (S.routeForm M e).connector_finish_view (S.routeForm_valid hm hlevels e)
      (by decide : (0:Int) ≤ 20) (by decide) _ _
      (by simpa only [S.routeForm_start] using S.variableTip_near M a e)
      (by simpa only [S.routeForm_finish] using S.clauseTip_near M a ha e) (S.connectorReverse M a e)

theorem connector_variable_window (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i : Fin 5) (q : Int × Int)
    (hq : NearPoint 10000 21 ((S.layout M).copyPoint (S.incidenceVariable M e)) q) :
    (Trace ((S.connectorChain M a ha e).path i) q ↔
      i = (if S.connectorReverse M a e then 4 else 0) ∧ Trace (S.variableStub M a ha e) q) ∧
    (q ∈ ends ((S.connectorChain M a ha e).path i) ↔
      i = (if S.connectorReverse M a e then 4 else 0) ∧ q ∈ ends (S.variableStub M a ha e)) := by
  have hp := near_common_center _ _ q (S.variableTip_near M a e) hq
  have h := S.variable_window_view hm hlevels a ha e
  exact ⟨h.trace i q hp,h.ends i q hp⟩

theorem connector_clause_window (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i : Fin 5) (q : Int × Int)
    (hq : NearPoint 10000 21 (S.clauseLocation M (S.incidenceClause e)) q) :
    (Trace ((S.connectorChain M a ha e).path i) q ↔
      i = (if S.connectorReverse M a e then 0 else 4) ∧ Trace (S.clauseStub M a ha e) q) ∧
    (q ∈ ends ((S.connectorChain M a ha e).path i) ↔
      i = (if S.connectorReverse M a e then 0 else 4) ∧ q ∈ ends (S.clauseStub M a ha e)) := by
  have hp := near_common_center _ _ q (S.clauseTip_near M a ha e) hq
  have h := S.clause_window_view hm hlevels a ha e
  exact ⟨h.trace i q hp,h.ends i q hp⟩

#print axioms variable_window_view
#print axioms clause_window_view
#print axioms connector_variable_window
#print axioms connector_clause_window

end CPGBookOccurrenceLayout.Input
