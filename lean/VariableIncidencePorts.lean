import BookIncidencePorts

/-! Every copy variable has precisely the original, outgoing and incoming
incidences. Their SAT ports and actual geometric directions are both injective,
including a one-occurrence cycle with two different implication incidences. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGVariableCycleRouting

variable {nv nc no : Nat}

def atVariable (S : Input nv nc no) (M : Int) (v : Fin no) (k : Fin 3) : Incidence no :=
  if k = 0 then .inl v else if k = 1 then .inr (v,false)
  else .inr ((S.layout M).next.symm v,true)

def variableDirections (S : Input nv nc no) (M : Int) (v : Fin no) (k : Fin 3) : Fin 4 :=
  if k = 0 then (if (S.layout M).lower v then 0 else 2)
  else if k = 1 then (if (S.layout M).lower v then 3 else 1)
  else if (S.layout M).lower v then 1 else 3

theorem atVariable_variable (S : Input nv nc no) (M : Int) (v : Fin no) (k : Fin 3) :
    S.incidenceVariable M (S.atVariable M v k) = v := by
  fin_cases k <;> simp [atVariable,incidenceVariable,Layout.chosen]

theorem atVariable_injective (S : Input nv nc no) (M : Int) (v : Fin no) :
    Function.Injective (S.atVariable M v) := by
  intro k l he
  fin_cases k <;> fin_cases l <;> simp_all [atVariable]

theorem atVariable_covers (S : Input nv nc no) (M : Int) (e : Incidence no) :
    ∃ k : Fin 3, S.atVariable M (S.incidenceVariable M e) k = e := by
  rcases e with o|⟨o,b⟩
  · exact ⟨0,rfl⟩
  · cases b
    · exact ⟨1,rfl⟩
    · refine ⟨2,?_⟩
      simp [atVariable,incidenceVariable,Layout.chosen]

theorem variableDirections_injective (S : Input nv nc no) (M : Int) (v : Fin no) :
    Function.Injective (S.variableDirections M v) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> cases hp : (S.layout M).lower v <;>
    simp_all [variableDirections]

theorem variablePorts_injective (S : Input nv nc no) (M : Int) (v : Fin no) :
    Function.Injective (fun k => S.incidenceVariablePort M (S.atVariable M v k)) := by
  intro k l he
  apply S.atVariable_injective M v
  apply Incidence.index.injective
  apply (S.normalized M).variable_slots
  apply Prod.ext
  · simp only [S.incidence_variable_matches,S.atVariable_variable]
  · simpa only [S.incidence_variable_port_matches] using he

theorem variable_departure_outward (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (v : Fin no) (k : Fin 3) :
    outward (S.variableDirections M v k) ((S.layout M).copyPoint v)
      ((S.incidencePath M (S.atVariable M v k)).getD 1 (0,0)) := by
  fin_cases k
  · have hh : 1 < (S.clause (S.sat.source.clause v)).level nc := by
      have := CPGBookCoordinates.Clause.valid_level_large (S.valid (S.sat.source.clause v))
      omega
    have h := CPGBookCoordinates.Clause.route_departure_outward
      (S.clause (S.sat.source.clause v)) M nc ((S.layout M).x v) hh (S.lower (S.sat.source.clause v))
    cases hp : S.lower (S.sat.source.clause v) <;>
      simpa [variableDirections,atVariable,incidencePath,originalRoute,layout,Layout.copyPoint,
        Layout.y,CPGBookCoordinates.Clause.pagePoint,HorizontalReflection.point,hp] using h
  · have h := (S.layout M).route_departure_outward hm (S.layout_bounded hm hlevels)
      (S.layout_distinct hm hlevels) v false
    cases hp : (S.layout M).lower v <;>
      simpa [variableDirections,atVariable,incidencePath,Layout.departureDirection,Layout.chosen,hp] using h
  · have h := (S.layout M).route_departure_outward hm (S.layout_bounded hm hlevels)
      (S.layout_distinct hm hlevels) ((S.layout M).next.symm v) true
    simpa [variableDirections,atVariable,incidencePath,Layout.departureDirection,Layout.chosen] using h

#print axioms atVariable_covers
#print axioms variableDirections_injective
#print axioms variablePorts_injective
#print axioms variable_departure_outward

end CPGBookOccurrenceLayout.Input
