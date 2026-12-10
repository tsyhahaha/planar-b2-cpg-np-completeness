import OriginalPortDirections

/-! Actual SAT port indices and signs for the unified incidence family,
and the clause-side direction map used for local template selection. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreTemplatePorts

variable {nv nc no : Nat}

def incidenceClausePort (S : Input nv nc no) : Incidence no → Fin 3
  | .inl o => S.sat.slot o
  | .inr (_,b) => if b then 1 else 0

def incidencePositive (S : Input nv nc no) : Incidence no → Bool
  | .inl o => S.sat.source.positive o
  | .inr (_,b) => b

def incidenceVariablePort (S : Input nv nc no) (M : Int) : Incidence no → Fin 4
  | .inl o => if S.sat.source.positive o then 0 else 1
  | .inr (o,false) => if S.sat.source.positive o then 1 else 3
  | .inr (o,true) => if S.sat.source.positive ((S.layout M).next o) then 2 else 0

theorem incidence_clause_port_matches (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.normalized M).clausePort (Incidence.index e) = S.incidenceClausePort e := by
  change S.sat.rawClausePort
    (finProdFinEquiv.symm (finProdFinEquiv (Incidence.raw e))) = _
  rw [Equiv.symm_apply_apply]
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> rfl

theorem incidence_positive_matches (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.normalized M).positive (Incidence.index e) = S.incidencePositive e := by
  change S.sat.rawPositive
    (finProdFinEquiv.symm (finProdFinEquiv (Incidence.raw e))) = _
  rw [Equiv.symm_apply_apply]
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> rfl

theorem incidence_variable_port_matches (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.normalized M).variablePort (Incidence.index e) = S.incidenceVariablePort M e := by
  change S.sat.rawVariablePort (S.layout M).next
    (finProdFinEquiv.symm (finProdFinEquiv (Incidence.raw e))) = _
  rw [Equiv.symm_apply_apply]
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> rfl

def clauseDirections (S : Input nv nc no) (M : Int) : (Fin nc ⊕ Fin no) → Fin 3 → Fin 4
  | .inl c => (S.clause c).portDirection (S.lower c)
  | .inr o => (S.layout M).clauseDirections o

theorem clauseDirections_injective (S : Input nv nc no) (M : Int) (c : Fin nc ⊕ Fin no) :
    Function.Injective (S.clauseDirections M c) := by
  cases c with
  | inl c => exact (S.clause c).portDirection_injective (S.lower c)
  | inr o => exact (S.layout M).clauseDirections_injective o

theorem incidence_arrival_outward (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (e : Incidence no) :
    outward (S.clauseDirections M (S.incidenceClause e) (S.incidenceClausePort e))
      (S.clauseLocation M (S.incidenceClause e))
      ((S.incidencePath M e).getD ((S.incidencePath M e).length-2) (0,0)) := by
  rcases e with o|⟨o,b⟩
  · exact CPGBookCoordinates.Clause.route_arrival_outward (S.valid _) hm (hlevels _)
      (S.lower (S.sat.source.clause o)) (S.sat.slot o) (S.slot_valid o)
  · have h := (S.layout M).route_arrival_outward hm (S.layout_distinct hm hlevels) o b
    change outward ((S.layout M).clauseDirections o (if b then 1 else 0))
      ((S.layout M).clausePoint M o)
      (((S.layout M).route M o b).getD (((S.layout M).route M o b).length-2) (0,0))
    rw [(S.layout M).clauseDirections_actual]
    exact h

#print axioms incidence_clause_port_matches
#print axioms incidence_positive_matches
#print axioms incidence_variable_port_matches
#print axioms clauseDirections_injective
#print axioms incidence_arrival_outward

end CPGBookOccurrenceLayout.Input
