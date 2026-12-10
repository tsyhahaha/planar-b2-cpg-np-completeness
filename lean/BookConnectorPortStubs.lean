import DirectionalConnectorStubs
import BookConnectorWindows
import PlacedTemplateWindows
import LocalConnectorStubs

/-! The actual window views are members of the already checked finite
port-stub family, translated to the selected node. Their tail modes satisfy
the one-port restriction; this preserves the actual template selection. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGPortStub
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGCoreTemplateSymmetry
open CPGConnectorChain CPGRouteSubdivision CPGPlacedTemplateWindows

theorem finite_stub_eq (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3) :
    CPGLocalConnectorStubs.stub i j s mode = path (direction s (baseDirection i j)) (tip i j s) mode := by
  rfl

theorem placed_path (K : Int) (v p : Int × Int) (d : Fin 4) (mode : Fin 3) :
    placedPath K v (path d p mode) = path d ((frame K v).point p) mode := by
  fin_cases d <;> fin_cases mode
  all_goals simp [placedPath,frame,Frame.path,Frame.point,signed,path,step,tail,Prod.ext_iff]
  all_goals omega

#print axioms finite_stub_eq
#print axioms placed_path

end CPGPortStub

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCoreTemplateCoverage CPGCoreTemplateSymmetry
open CPGConnectorChain CPGRoutePerturbation CPGPlacedTemplateWindows

variable {nv nc no : Nat}

def variableStubMode (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Fin 3 :=
  ((S.routeForm M e).connectorForm 10000 (S.variableTip M a e) (S.clauseTip M a ha e)).startMode
    (S.connectorReverse M a e)

def clauseStubMode (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Fin 3 :=
  ((S.routeForm M e).connectorForm 10000 (S.variableTip M a e) (S.clauseTip M a ha e)).finishMode
    (S.connectorReverse M a e)

theorem variableStubMode_allowed (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    S.variableStubMode M a ha e = 0 ∨ S.variableValue M a e = true := by
  have hz := ((S.routeForm M e).connectorForm 10000 (S.variableTip M a e) (S.clauseTip M a ha e)).startMode_zero
    (S.connectorReverse M a e)
  have h := S.connector_starts_one M a ha e
  cases hr : S.connectorReverse M a e
  · exact Or.inr (by simpa only [hr,Bool.false_eq_true,if_false] using h)
  · exact Or.inl (hz.mpr hr)

theorem clauseStubMode_allowed (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    S.clauseStubMode M a ha e = 0 ∨ S.clauseValue M a ha e = true := by
  have hz := ((S.routeForm M e).connectorForm 10000 (S.variableTip M a e) (S.clauseTip M a ha e)).finishMode_zero
    (S.connectorReverse M a e)
  have h := S.connector_starts_one M a ha e
  cases hr : S.connectorReverse M a e
  · exact Or.inl (hz.mpr hr)
  · exact Or.inr (by simpa only [hr,if_true] using h)

theorem variableStub_directional (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    S.variableStub M a ha e = CPGPortStub.path
      (S.variableDirections M (S.incidenceVariable M e) (variableIndex e))
      (S.variableTip M a e) (S.variableStubMode M a ha e) := by
  exact (S.routeForm M e).startStub_directional 10000 _ _ _ _
    (S.placedRoute_departure hm hlevels a ha e)

theorem clauseStub_directional (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    S.clauseStub M a ha e = CPGPortStub.path
      (S.clauseDirections M (S.incidenceClause e) (S.incidenceClausePort e))
      (S.clauseTip M a ha e) (S.clauseStubMode M a ha e) := by
  exact (S.routeForm M e).finishStub_directional 10000 _ _ _ _
    (S.placedRoute_arrival hm hlevels a ha e)

theorem variableStub_finite (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    let c := S.variableTemplate M a (S.incidenceVariable M e)
    S.variableStub M a ha e = placedPath 10000 ((S.layout M).copyPoint (S.incidenceVariable M e))
      (CPGLocalConnectorStubs.stub ⟨c.template.val,by omega⟩ (permutation c.matching (variableIndex e))
        c.spatial (S.variableStubMode M a ha e)) := by
  dsimp only
  rw [S.variableStub_directional hm hlevels a ha e,CPGPortStub.finite_stub_eq,CPGPortStub.placed_path]
  rw [S.variableTemplate_directions]
  rfl

theorem clauseStub_finite (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    let c := S.clauseTemplate M a ha (S.incidenceClause e)
    S.clauseStub M a ha e = placedPath 10000 (S.clauseLocation M (S.incidenceClause e))
      (CPGLocalConnectorStubs.stub ⟨c.template.val+4,by omega⟩ (permutation c.matching (S.incidenceClausePort e))
        c.spatial (S.clauseStubMode M a ha e)) := by
  dsimp only
  rw [S.clauseStub_directional hm hlevels a ha e,CPGPortStub.finite_stub_eq,CPGPortStub.placed_path]
  rw [S.clauseTemplate_directions]
  rfl

#print axioms variableStubMode_allowed
#print axioms clauseStubMode_allowed
#print axioms variableStub_directional
#print axioms clauseStub_directional
#print axioms variableStub_finite
#print axioms clauseStub_finite

end CPGBookOccurrenceLayout.Input
