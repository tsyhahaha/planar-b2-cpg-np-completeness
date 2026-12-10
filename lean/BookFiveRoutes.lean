import FiveSegmentSimplicity
import BookPlacedClearance

/-! The actual template-to-template route refined to exactly five axial
segments. This proves a simple routing skeleton; internal B1 paths and free
tails remain a separate construction obligation. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGRouteSubdivision CPGVariableCyclePaths

variable {nv nc no : Nat}

def fiveRoute (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Path :=
  five (S.placedRoute M a ha e) (S.variableDirections M (S.incidenceVariable M e) (variableIndex e))

theorem fiveRoute_endpoints (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    (S.fiveRoute M a ha e).length = 6 ∧
    (S.fiveRoute M a ha e).headD (0,0) = S.variableTip M a e ∧
    (S.fiveRoute M a ha e).getLastD (0,0) = S.clauseTip M a ha e := by
  have h := S.placedRoute_endpoints M a ha e
  have hh := five_endpoints (S.placedRoute M a ha e)
    (S.variableDirections M (S.incidenceVariable M e) (variableIndex e)) h.2.2.1 h.2.2.2
  exact ⟨hh.1,hh.2.1.trans h.1,hh.2.2.trans h.2.1⟩

theorem fiveRoute_segments (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) : (segments (S.fiveRoute M a ha e)).length = 5 := by
  have h := S.placedRoute_endpoints M a ha e
  exact five_segments _ _ h.2.2.1 h.2.2.2

theorem fiveRoute_axial (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : (segments (S.fiveRoute M a ha e)).all axial = true := by
  apply five_axial _ _ (S.placedRoute_checked hm hlevels a ha e)
  · simpa only [(S.placedRoute_endpoints M a ha e).1] using S.placedRoute_departure hm hlevels a ha e
  · simpa only [(S.placedRoute_endpoints M a ha e).1] using S.placedRoute_first_gap hm hlevels a ha e

theorem fiveRoute_pair (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i j : Fin 5) (hij : i.val < j.val) :
    intersection ((segments (S.fiveRoute M a ha e)).getD i.val ((0,0),(0,0)))
      ((segments (S.fiveRoute M a ha e)).getD j.val ((0,0),(0,0))) =
      if j.val = i.val+1 then .point ((S.fiveRoute M a ha e).getD j.val (0,0)) else .none := by
  apply five_pair_intersections _ _ (S.placedRoute_checked hm hlevels a ha e) ?_ ?_ i j hij
  · simpa only [(S.placedRoute_endpoints M a ha e).1] using S.placedRoute_departure hm hlevels a ha e
  · simpa only [(S.placedRoute_endpoints M a ha e).1] using S.placedRoute_first_gap hm hlevels a ha e

theorem fiveRoute_trace_subset (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (q : Int × Int) (hq : Trace (S.fiveRoute M a ha e) q) :
    Trace (S.placedRoute M a ha e) q := by
  have h := S.placedRoute_endpoints M a ha e
  apply five_trace_subset _ _ h.2.2.1 h.2.2.2 ?_ ?_ q hq
  · simpa only [h.1] using S.placedRoute_departure hm hlevels a ha e
  · simpa only [h.1] using S.placedRoute_first_gap hm hlevels a ha e

theorem fiveRoute_neighborhood_corridor (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (p q : Int × Int) (hp : Trace (S.fiveRoute M a ha e) p)
    (hq : NearPoint 1 1 p q) : S.incidenceTube M 10000 21 e q :=
  S.route_neighborhood_corridor M a ha e q ⟨p,S.fiveRoute_trace_subset hm hlevels a ha e p hp,hq⟩

#print axioms fiveRoute_endpoints
#print axioms fiveRoute_segments
#print axioms fiveRoute_axial
#print axioms fiveRoute_pair
#print axioms fiveRoute_trace_subset
#print axioms fiveRoute_neighborhood_corridor

end CPGBookOccurrenceLayout.Input
