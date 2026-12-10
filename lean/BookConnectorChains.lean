import AdjustedConnector
import BookPlacedClearance

/-! Five actual B1 paths for each book incidence. Their orientation starts
at a one-terminal. Same-chain contacts/free tails and disjointness of unrelated
incidences are proved; interactions inside a shared node window remain separate. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths CPGConnectorChain

variable {nv nc no : Nat}

def connectorReverse (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) : Bool :=
  !(S.variableValue M a e)

theorem connector_starts_one (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    if S.connectorReverse M a e then S.clauseValue M a ha e = true else S.variableValue M a e = true := by
  have h := S.connector_compatible M a ha e
  cases hv : S.variableValue M a e <;> simp [connectorReverse,hv] at h ⊢
  exact h

def connectorChain (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Data :=
  (S.routeForm M e).connector 10000 (S.variableTip M a e) (S.clauseTip M a ha e)
    (S.connectorReverse M a e)

theorem connectorChain_valid (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : (S.connectorChain M a ha e).Valid :=
  (S.routeForm M e).connector_valid (S.routeForm_valid hm hlevels e)
    (by decide : (0:Int) ≤ 20) (by decide) _ _
    (by simpa only [S.routeForm_start] using S.variableTip_near M a e)
    (by simpa only [S.routeForm_finish] using S.clauseTip_near M a ha e) _

theorem connectorChain_endpoints (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    (S.connectorChain M a ha e).node 0 =
      (if S.connectorReverse M a e then S.clauseTip M a ha e else S.variableTip M a e) ∧
    (S.connectorChain M a ha e).node 5 =
      (if S.connectorReverse M a e then S.variableTip M a e else S.clauseTip M a ha e) :=
  (S.routeForm M e).connector_endpoints _ _ _ _

theorem connectorChain_neighborhood (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i : Fin 5) (q : Int × Int)
    (hq : Trace ((S.connectorChain M a ha e).path i) q) : S.RouteNeighborhood M a ha e q :=
  (S.routeForm M e).connector_neighborhood (S.routeForm_valid hm hlevels e)
    (by decide : (0:Int) ≤ 20) (by decide) _ _
    (by simpa only [S.routeForm_start] using S.variableTip_near M a e)
    (by simpa only [S.routeForm_finish] using S.clauseTip_near M a ha e) _ i q hq

theorem connectorChain_corridor (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i : Fin 5) (q : Int × Int)
    (hq : Trace ((S.connectorChain M a ha e).path i) q) : S.incidenceTube M 10000 21 e q :=
  S.route_neighborhood_corridor M a ha e q (S.connectorChain_neighborhood hm hlevels a ha e i q hq)

theorem connectorChains_nonincident (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hv : S.incidenceVariable M e ≠ S.incidenceVariable M f)
    (hc : S.incidenceClause e ≠ S.incidenceClause f) (i j : Fin 5) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path i) q ∧ Trace ((S.connectorChain M a ha f).path j) q) := by
  rintro ⟨he,hf⟩
  exact S.nonincident_tubes_disjoint hm hlevels (by decide : (0:Int) ≤ 21) (by decide) e f hv hc q
    ⟨S.connectorChain_corridor hm hlevels a ha e i q he,S.connectorChain_corridor hm hlevels a ha f j q hf⟩

theorem connectorChains_meet (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (i j : Fin 5) (q : Int × Int)
    (he : Trace ((S.connectorChain M a ha e).path i) q)
    (hf : Trace ((S.connectorChain M a ha f).path j) q) :
    ∃ p, S.IncidenceMeeting M e f p ∧ NearPoint 10000 21 p q :=
  S.incidence_tube_meet hm hlevels (by decide : (0:Int) ≤ 21) (by decide) e f hne q
    (S.connectorChain_corridor hm hlevels a ha e i q he) (S.connectorChain_corridor hm hlevels a ha f j q hf)

#print axioms connector_starts_one
#print axioms connectorChain_valid
#print axioms connectorChain_endpoints
#print axioms connectorChain_corridor
#print axioms connectorChains_nonincident
#print axioms connectorChains_meet

end CPGBookOccurrenceLayout.Input
