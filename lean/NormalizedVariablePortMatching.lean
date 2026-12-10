import NormalizedVariablePorts
import CorePortPatchShape
import SATNormalization

/-! The finite wheel patches use exactly the original normalization's port
numbers. Incoming implication occurrences retain their original odd dart and
reversed edge orientation; no occurrence is renamed or dropped. -/

set_option autoImplicit false

namespace CPGNormalizedVariablePortMatching
open CPGNormalizedIncidenceRotation CPGNormalizedVariablePorts CPGCorePortPatchShape
open CPGSATNormalization

variable {nv nc n : Nat} (S : Input nv nc n) (P : Equiv.Perm (Fin n))

def occurrence (o : Fin n) (i : Fin 3) : Fin n × Fin 3 :=
  ![(o,0),(P.symm o,2),(o,1)] i

theorem variable_of_occurrence (o : Fin n) (i : Fin 3) : Input.rawVar P (occurrence P o i)=o := by
  fin_cases i <;> simp [occurrence,Input.rawVar]

theorem port (o : Fin n) (i : Fin 3) :
    S.rawVariablePort P (occurrence P o i)=
      (if S.source.positive o then positiveSlots i else negativeSlots i) := by
  cases h : S.source.positive o <;> fin_cases i <;>
    simp [occurrence,Input.rawVariablePort,positiveSlots,negativeSlots,h]

theorem actual_variable (o : Fin n) (i : Fin 3) :
    (S.normalized P).var (finProdFinEquiv (occurrence P o i))=o := by
  simpa only [Input.normalized,Equiv.symm_apply_apply] using variable_of_occurrence P o i

theorem actual_port (o : Fin n) (i : Fin 3) :
    (S.normalized P).variablePort (finProdFinEquiv (occurrence P o i))=
      (if S.source.positive o then positiveSlots i else negativeSlots i) := by
  simpa only [Input.normalized,Equiv.symm_apply_apply] using port S P o i

theorem incidence_dart (o : Fin n) (i : Fin 3) :
    (portDart P o i).val=2*(finProdFinEquiv (occurrence P o i)).val+(if i=1 then 1 else 0) := by
  fin_cases i <;> simp [portDart,occurrence,dart_val,finProdFinEquiv] <;> omega

#print axioms actual_variable
#print axioms actual_port
#print axioms incidence_dart

end CPGNormalizedVariablePortMatching
