import BookRouteDirections

/-! Concrete routes between the tips of the actually selected templates.
The scale is fixed at 10000, and all template offsets lie in the radius-20
square. The resulting route has at most two bends and a long first segment. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGCoreTemplatePorts
open CPGIntegerRouteClearance

theorem tip_inside : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    -20 ≤ (tip i j s).1 ∧ (tip i j s).1 ≤ 20 ∧
    -20 ≤ (tip i j s).2 ∧ (tip i j s).2 ≤ 20 := by decide

def placedTip (K : Int) (p : Int × Int) (i : Fin 6) (j : Fin 3) (s : Fin 8) : Int × Int :=
  (K*p.1+(tip i j s).1,K*p.2+(tip i j s).2)

theorem placedTip_near (K : Int) (p : Int × Int) (i : Fin 6) (j : Fin 3) (s : Fin 8) :
    NearPoint K 20 p (placedTip K p i j s) := by
  have h := tip_inside i j s
  unfold NearPoint placedTip
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

end CPGCoreTemplatePorts

namespace CPGBookOccurrenceLayout.Input
open CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGCoreTemplateSymmetry
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGRoutePerturbation CPGVariableCyclePaths

variable {nv nc no : Nat}

def variableTip (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) : Int × Int :=
  let v := S.incidenceVariable M e
  let c := S.variableTemplate M a v
  placedTip 10000 ((S.layout M).copyPoint v) ⟨c.template.val,by omega⟩
    (permutation c.matching (variableIndex e)) c.spatial

def clauseTip (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Int × Int :=
  let v := S.incidenceClause e
  let c := S.clauseTemplate M a ha v
  placedTip 10000 (S.clauseLocation M v) ⟨c.template.val+4,by omega⟩
    (permutation c.matching (S.incidenceClausePort e)) c.spatial

theorem variableTip_near (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) :
    NearPoint 10000 20 ((S.layout M).copyPoint (S.incidenceVariable M e)) (S.variableTip M a e) :=
  placedTip_near _ _ _ _ _

theorem clauseTip_near (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    NearPoint 10000 20 (S.clauseLocation M (S.incidenceClause e)) (S.clauseTip M a ha e) :=
  placedTip_near _ _ _ _ _

def placedRoute (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Path :=
  S.adjustedIncidence M 10000 e (S.variableTip M a e) (S.clauseTip M a ha e)

theorem placedRoute_endpoints (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    (S.placedRoute M a ha e).headD (0,0) = S.variableTip M a e ∧
    (S.placedRoute M a ha e).getLastD (0,0) = S.clauseTip M a ha e ∧
    2 ≤ (S.placedRoute M a ha e).length ∧ (S.placedRoute M a ha e).length ≤ 4 :=
  S.adjustedIncidence_endpoints M 10000 e _ _

theorem placedRoute_checked (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : pathCheck (S.placedRoute M a ha e) = true :=
  S.adjustedIncidence_checked hm hlevels (by decide : (0:Int) ≤ 20) (by decide) e _ _
    (S.variableTip_near M a e) (S.clauseTip_near M a ha e)

theorem placedRoute_corridor (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) (q : Int × Int)
    (hq : Trace (S.placedRoute M a ha e) q) : Corridor 10000 20 (S.incidencePath M e) q :=
  S.adjustedIncidence_corridor (by decide : (0:Int) ≤ 20) (by decide) e _ _ q
    (S.variableTip_near M a e) (S.clauseTip_near M a ha e) hq

theorem placedRoute_departure (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    outward (S.variableDirections M (S.incidenceVariable M e) (variableIndex e))
      (S.variableTip M a e) ((S.placedRoute M a ha e).getD 1 (0,0)) :=
  S.adjustedIncidence_departure hm hlevels (by decide : (0:Int) ≤ 20) (by decide) e _ _
    (S.variableTip_near M a e) (S.clauseTip_near M a ha e)

theorem placedRoute_arrival (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    outward (S.clauseDirections M (S.incidenceClause e) (S.incidenceClausePort e))
      (S.clauseTip M a ha e) ((S.placedRoute M a ha e).getD ((S.placedRoute M a ha e).length-2) (0,0)) :=
  S.adjustedIncidence_arrival hm hlevels (by decide : (0:Int) ≤ 20) (by decide) e _ _
    (S.variableTip_near M a e) (S.clauseTip_near M a ha e)

theorem placedRoute_first_gap (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    1000 ≤ distance (S.variableTip M a e) ((S.placedRoute M a ha e).getD 1 (0,0)) :=
  S.adjustedIncidence_first_gap hm hlevels (by decide : (0:Int) ≤ 20) (by decide) (by decide)
    e _ _ (S.variableTip_near M a e) (S.clauseTip_near M a ha e)

#print axioms placedRoute_endpoints
#print axioms placedRoute_checked
#print axioms placedRoute_corridor
#print axioms placedRoute_departure
#print axioms placedRoute_arrival
#print axioms placedRoute_first_gap

end CPGBookOccurrenceLayout.Input
