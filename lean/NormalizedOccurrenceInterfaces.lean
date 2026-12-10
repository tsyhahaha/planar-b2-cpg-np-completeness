import CoreOccurrenceInterfaces
import NormalizedVariablePortMatching
import NormalizedImplicationPorts
import FormulaClausePortMatching

/-! The occurrence interfaces are instantiated by the unchanged normalized
instance. Their coverage/bounds are proved for every occurrence, including
incoming implications and unused original clause slots. -/

set_option autoImplicit false

namespace CPGNormalizedOccurrenceInterfaces
open CPGCoreOccurrenceInterfaces CPGSATNormalization

variable {nv nc n : Nat} (S : Input nv nc n) (P : Equiv.Perm (Fin n))

def variableInterface (o : Fin n) : Variable (S.normalized P) o where
  sign := S.source.positive o
  occurrence i := finProdFinEquiv (CPGNormalizedVariablePortMatching.occurrence P o i)
  var_eq := CPGNormalizedVariablePortMatching.actual_variable S P o
  port_eq := CPGNormalizedVariablePortMatching.actual_port S P o
  covers := by
    intro t h
    obtain ⟨⟨p,k⟩,rfl⟩ := finProdFinEquiv.surjective t
    change Input.rawVar P (finProdFinEquiv.symm (finProdFinEquiv (p,k)))=o at h
    rw [Equiv.symm_apply_apply] at h
    fin_cases k
    · change p=o at h
      subst o
      exact ⟨0,rfl⟩
    · change p=o at h
      subst o
      exact ⟨2,rfl⟩
    · change P p=o at h
      subst o
      refine ⟨1,?_⟩
      change finProdFinEquiv (P.symm (P p),(2 : Fin 3))=finProdFinEquiv (p,2)
      rw [Equiv.symm_apply_apply]

def implicationInterface (o : Fin n) :
    Clause (S.normalized P) (finSumFinEquiv (Sum.inr o)) 2 where
  occurrence i := finProdFinEquiv (CPGNormalizedImplicationPorts.occurrence o i)
  clause_eq := CPGNormalizedImplicationPorts.actual_clause P S o
  slot_eq := by
    intro i
    rw [CPGNormalizedImplicationPorts.actual_port]
    rfl
  bound := by
    intro t h
    obtain ⟨⟨p,k⟩,rfl⟩ := finProdFinEquiv.surjective t
    change finSumFinEquiv (S.rawClause (finProdFinEquiv.symm (finProdFinEquiv (p,k))))=
      finSumFinEquiv (Sum.inr o) at h
    have hh := finSumFinEquiv.injective h
    rw [Equiv.symm_apply_apply] at hh
    change (S.rawClausePort (finProdFinEquiv.symm (finProdFinEquiv (p,k)))).val<2
    rw [Equiv.symm_apply_apply]
    fin_cases k <;> simp_all [Input.rawClause,Input.rawClausePort]

open Complexity Complexity.SAT CPGBookSource
variable {K : Nat} {f : CNF} (F : Formula K f)
  (Q : Equiv.Perm (Fin (occurrenceCount f)))

def originalClauseInterface (j : Fin f.length) :
    Clause (F.satInput.normalized Q) (finSumFinEquiv (Sum.inl j)) f[j].length where
  occurrence i := finProdFinEquiv (F.clauseOccurrence j i,(0 : Fin 3))
  clause_eq i := CPGFormulaClausePortMatching.actual_clause F Q j rfl i
  slot_eq i := CPGFormulaClausePortMatching.actual_slot F Q j rfl i
  bound := by
    intro t h
    obtain ⟨⟨p,k⟩,rfl⟩ := finProdFinEquiv.surjective t
    change finSumFinEquiv (F.satInput.rawClause (finProdFinEquiv.symm (finProdFinEquiv (p,k))))=
      finSumFinEquiv (Sum.inl j) at h
    have hh := finSumFinEquiv.injective h
    rw [Equiv.symm_apply_apply] at hh
    change (F.satInput.rawClausePort (finProdFinEquiv.symm (finProdFinEquiv (p,k)))).val<f[j].length
    rw [Equiv.symm_apply_apply]
    fin_cases k
    · have hp : F.satInput.source.clause p=j := by
        simpa [Input.rawClause] using hh
      exact CPGFormulaClausePortIndex.slot_bound F j p hp
    · simp [Input.rawClause] at hh
    · simp [Input.rawClause] at hh

#print axioms variableInterface
#print axioms implicationInterface
#print axioms originalClauseInterface

end CPGNormalizedOccurrenceInterfaces
