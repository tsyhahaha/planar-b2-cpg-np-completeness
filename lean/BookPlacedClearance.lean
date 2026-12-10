import BookPlacedRoutes
import BookIncidenceClearance

/-! Separation for the actual placed routes, including every point at
coordinate distance at most one from them. This covers possible unit tails,
but does not settle the remaining contacts inside common node windows. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGRoutePerturbation CPGVariableCyclePaths

variable {nv nc no : Nat}

def RouteNeighborhood (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) (q : Int × Int) : Prop :=
  ∃ p, Trace (S.placedRoute M a ha e) p ∧ NearPoint 1 1 p q

theorem route_neighborhood_corridor (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) (q : Int × Int)
    (hq : S.RouteNeighborhood M a ha e q) : S.incidenceTube M 10000 21 e q := by
  obtain ⟨p,hp,hpq⟩ := hq
  obtain ⟨s,hs,hsp⟩ := S.placedRoute_corridor M a ha e p hp
  exact ⟨s,hs,tube_unit_neighborhood s.1 s.2 p q hsp hpq⟩

theorem route_neighborhood_meet (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (q : Int × Int)
    (he : S.RouteNeighborhood M a ha e q) (hf : S.RouteNeighborhood M a ha f q) :
    ∃ p, S.IncidenceMeeting M e f p ∧ NearPoint 10000 21 p q :=
  S.incidence_tube_meet hm hlevels (by decide : (0:Int) ≤ 21) (by decide) e f hne q
    (S.route_neighborhood_corridor M a ha e q he) (S.route_neighborhood_corridor M a ha f q hf)

theorem nonincident_neighborhoods_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hv : S.incidenceVariable M e ≠ S.incidenceVariable M f)
    (hc : S.incidenceClause e ≠ S.incidenceClause f) :
    ∀ q, ¬(S.RouteNeighborhood M a ha e q ∧ S.RouteNeighborhood M a ha f q) := by
  rintro q ⟨he,hf⟩
  exact S.nonincident_tubes_disjoint hm hlevels (by decide : (0:Int) ≤ 21) (by decide) e f hv hc q
    ⟨S.route_neighborhood_corridor M a ha e q he,S.route_neighborhood_corridor M a ha f q hf⟩

theorem placedRoute_meet (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) (hne : e ≠ f) (q : Int × Int)
    (he : Trace (S.placedRoute M a ha e) q) (hf : Trace (S.placedRoute M a ha f) q) :
    ∃ p, S.IncidenceMeeting M e f p ∧ NearPoint 10000 20 p q :=
  S.incidence_tube_meet hm hlevels (by decide : (0:Int) ≤ 20) (by decide) e f hne q
    (S.placedRoute_corridor M a ha e q he) (S.placedRoute_corridor M a ha f q hf)

#print axioms route_neighborhood_corridor
#print axioms route_neighborhood_meet
#print axioms nonincident_neighborhoods_disjoint
#print axioms placedRoute_meet

end CPGBookOccurrenceLayout.Input
