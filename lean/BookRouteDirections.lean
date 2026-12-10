import BookRouteForms
import OrientedRouteDirections
import BookTemplateAssignment

/-! The adjusted actual incidence has the directions already established
for the original book layout, and has a quantitatively long first segment. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGRoutePerturbation CPGIntegerRouteClearance CPGCoreTemplatePorts

variable {nv nc no : Nat}

theorem adjustedIncidence_departure (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R+2 ≤ K)
    (e : Incidence no) (a b : Int × Int)
    (ha : NearPoint K R ((S.layout M).copyPoint (S.incidenceVariable M e)) a)
    (hb : NearPoint K R (S.clauseLocation M (S.incidenceClause e)) b) :
    outward (S.variableDirections M (S.incidenceVariable M e) (variableIndex e))
      a ((S.adjustedIncidence M K e a b).getD 1 (0,0)) := by
  apply (S.routeForm M e).adjusted_first_outward (S.routeForm_valid hm hlevels e) hR hK a b
    (by simpa only [S.routeForm_start] using ha) (by simpa only [S.routeForm_finish] using hb)
  have h := S.variable_departure_outward hm hlevels (S.incidenceVariable M e) (variableIndex e)
  simpa only [S.atVariable_index,S.routeForm_start,S.routeForm_points] using h

theorem adjustedIncidence_arrival (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R+2 ≤ K)
    (e : Incidence no) (a b : Int × Int)
    (ha : NearPoint K R ((S.layout M).copyPoint (S.incidenceVariable M e)) a)
    (hb : NearPoint K R (S.clauseLocation M (S.incidenceClause e)) b) :
    outward (S.clauseDirections M (S.incidenceClause e) (S.incidenceClausePort e)) b
      ((S.adjustedIncidence M K e a b).getD ((S.adjustedIncidence M K e a b).length-2) (0,0)) := by
  apply (S.routeForm M e).adjusted_last_outward (S.routeForm_valid hm hlevels e) hR hK a b
    (by simpa only [S.routeForm_start] using ha) (by simpa only [S.routeForm_finish] using hb)
  simpa only [S.routeForm_finish,S.routeForm_points] using S.incidence_arrival_outward hm hlevels e

theorem adjustedIncidence_first_gap (S : Input nv nc no) {M K R D : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hK : 2*R+2*D+2 ≤ K) (e : Incidence no) (a b : Int × Int)
    (ha : NearPoint K R ((S.layout M).copyPoint (S.incidenceVariable M e)) a)
    (hb : NearPoint K R (S.clauseLocation M (S.incidenceClause e)) b) :
    D ≤ distance a ((S.adjustedIncidence M K e a b).getD 1 (0,0)) :=
  (S.routeForm M e).adjusted_first_gap (S.routeForm_valid hm hlevels e) hR hD hK a b
    (by simpa only [S.routeForm_start] using ha) (by simpa only [S.routeForm_finish] using hb)

#print axioms adjustedIncidence_departure
#print axioms adjustedIncidence_arrival
#print axioms adjustedIncidence_first_gap

end CPGBookOccurrenceLayout.Input
