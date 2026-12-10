import NormalizedVariablePorts
import NormalizedImplicationPorts

/-! Actual variable, implication-clause and original-clause darts remain
distinct, even for singleton occurrence cycles and parallel incidences. -/

set_option autoImplicit false

namespace CPGNormalizedPortDisjoint
open CPGNormalizedIncidenceRotation

variable {n : Nat} (P : Equiv.Perm (Fin n))

theorem variable_pair (o p : Fin n) (hne : o≠p) (i j : Fin 3) :
    CPGNormalizedVariablePorts.portDart P o i≠CPGNormalizedVariablePorts.portDart P p j := by
  fin_cases i <;> fin_cases j <;>
    simp [CPGNormalizedVariablePorts.portDart,dart_injective,hne]

theorem implications (o p : Fin n) (hne : o≠p) (i j : Fin 2) :
    CPGNormalizedImplicationPorts.portDart o i≠CPGNormalizedImplicationPorts.portDart p j := by
  fin_cases i <;> fin_cases j <;>
    simp [CPGNormalizedImplicationPorts.portDart,dart_injective,hne]

theorem variable_implication (o p : Fin n) (i : Fin 3) (j : Fin 2) :
    CPGNormalizedVariablePorts.portDart P o i≠CPGNormalizedImplicationPorts.portDart p j := by
  fin_cases i <;> fin_cases j <;>
    simp [CPGNormalizedVariablePorts.portDart,CPGNormalizedImplicationPorts.portDart,dart_injective]

theorem variable_original (o p : Fin n) (i : Fin 3) :
    CPGNormalizedVariablePorts.portDart P o i≠dart p (1 : Fin 6) := by
  fin_cases i <;> simp [CPGNormalizedVariablePorts.portDart,dart_injective]

theorem implication_original (o p : Fin n) (i : Fin 2) :
    CPGNormalizedImplicationPorts.portDart o i≠dart p (1 : Fin 6) := by
  fin_cases i <;> simp [CPGNormalizedImplicationPorts.portDart,dart_injective]

#print axioms variable_pair
#print axioms implications
#print axioms variable_implication
#print axioms variable_original
#print axioms implication_original

end CPGNormalizedPortDisjoint
