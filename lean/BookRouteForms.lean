import OrientedRoutePerturbation
import BookIncidenceVertices

/-! The actual book-incidence paths are instances of the explicit route
forms. Their endpoint adjustment is a concrete path constructor with universal
validity, endpoint and corridor proofs, not a new routing assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGRoutePerturbation

variable {no nv : Nat}

def routeForm (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) : Form :=
  let p := L.chosen o incoming
  if L.lower o ≠ L.lower (L.next o) then
    .corner (2*L.x p) (L.outer M o false) (L.y p) 0
  else if L.increasing o then
    .line (2*L.x p) (L.x o+L.x (L.next o)) (L.y p)
  else .detour (2*L.x p) (L.outer M o incoming) (L.center M o) (L.y p) (-2*L.y p)

theorem routeForm_points (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    (L.routeForm M o incoming).points = L.route M o incoming := by
  unfold routeForm route
  dsimp only
  split_ifs <;> rfl

end CPGVariableCycleRouting.Layout

namespace CPGBookOccurrenceLayout.Input
open CPGRoutePerturbation CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths

variable {nv nc no : Nat}

def originalForm (S : Input nv nc no) (M : Int) (o : Fin no) : OrientedForm where
  vertical := true
  form :=
    let c := S.clause (S.sat.source.clause o)
    let x := (S.layout M).x o
    let p := S.lower (S.sat.source.clause o)
    let lo := if p then -2 else 2
    let hi := if p then -2*c.level nc else 2*c.level nc
    if 2*x = c.center2 M nc then .line lo hi (2*x)
    else .corner lo hi (2*x) (c.center2 M nc)

theorem originalForm_points (S : Input nv nc no) (M : Int) (o : Fin no) :
    (S.originalForm M o).points = S.originalRoute M o := by
  unfold originalForm OrientedForm.points originalRoute
  dsimp only
  cases hp : S.lower (S.sat.source.clause o)
  all_goals simp only [Bool.false_eq_true,if_false,if_true]
  all_goals unfold CPGBookCoordinates.Clause.routeOn CPGBookCoordinates.Clause.sheetPath CPGBookCoordinates.Clause.route
  all_goals split_ifs
  all_goals simp_all [flipPath,AxisSwap.path,AxisSwap.point,Form.points,straight,elbow,
    HorizontalReflection.path,HorizontalReflection.point]

def routeForm (S : Input nv nc no) (M : Int) : Incidence no → OrientedForm
  | .inl o => S.originalForm M o
  | .inr (o,b) => ⟨false,(S.layout M).routeForm M o b⟩

theorem routeForm_points (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.routeForm M e).points = S.incidencePath M e := by
  rcases e with o|⟨o,b⟩
  · exact S.originalForm_points M o
  · exact (S.layout M).routeForm_points M o b

theorem routeForm_valid (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (e : Incidence no) : (S.routeForm M e).Valid := by
  apply (S.routeForm M e).valid_of_checked
  rw [S.routeForm_points]
  exact S.incidence_checked hm hlevels e

theorem routeForm_start (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.routeForm M e).start = (S.layout M).copyPoint (S.incidenceVariable M e) := by
  have h := (S.routeForm M e).endpoints
  rw [S.routeForm_points] at h
  exact h.1.symm.trans (S.incidence_endpoints M e).1

theorem routeForm_finish (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.routeForm M e).finish = S.clauseLocation M (S.incidenceClause e) := by
  have h := (S.routeForm M e).endpoints
  rw [S.routeForm_points] at h
  exact h.2.symm.trans (S.incidence_endpoints M e).2.1

def adjustedIncidence (S : Input nv nc no) (M K : Int) (e : Incidence no) (a b : Int × Int) : Path :=
  (S.routeForm M e).adjusted K a b

theorem adjustedIncidence_endpoints (S : Input nv nc no) (M K : Int) (e : Incidence no) (a b : Int × Int) :
    (S.adjustedIncidence M K e a b).headD (0,0) = a ∧
    (S.adjustedIncidence M K e a b).getLastD (0,0) = b ∧
    2 ≤ (S.adjustedIncidence M K e a b).length ∧ (S.adjustedIncidence M K e a b).length ≤ 4 :=
  (S.routeForm M e).adjusted_endpoints K a b

theorem adjustedIncidence_checked (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R+2 ≤ K)
    (e : Incidence no) (a b : Int × Int)
    (ha : NearPoint K R ((S.layout M).copyPoint (S.incidenceVariable M e)) a)
    (hb : NearPoint K R (S.clauseLocation M (S.incidenceClause e)) b) :
    pathCheck (S.adjustedIncidence M K e a b) = true :=
  (S.routeForm M e).adjusted_checked (S.routeForm_valid hm hlevels e) hR hK a b
    (by simpa only [S.routeForm_start] using ha) (by simpa only [S.routeForm_finish] using hb)

theorem adjustedIncidence_corridor (S : Input nv nc no) {M K R : Int} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (e : Incidence no) (a b q : Int × Int)
    (ha : NearPoint K R ((S.layout M).copyPoint (S.incidenceVariable M e)) a)
    (hb : NearPoint K R (S.clauseLocation M (S.incidenceClause e)) b)
    (hq : Trace (S.adjustedIncidence M K e a b) q) : Corridor K R (S.incidencePath M e) q := by
  have h := (S.routeForm M e).adjusted_corridor hR hK a b
    (by simpa only [S.routeForm_start] using ha) (by simpa only [S.routeForm_finish] using hb) q hq
  simpa only [S.routeForm_points] using h

#print axioms routeForm_points
#print axioms routeForm_valid
#print axioms adjustedIncidence_endpoints
#print axioms adjustedIncidence_checked
#print axioms adjustedIncidence_corridor

end CPGBookOccurrenceLayout.Input
