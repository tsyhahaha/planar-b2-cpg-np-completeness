import CorePortPatchShape
import SATCoreGraph

/-! Original occurrence selectors needed to label the finite patches inside
the unchanged SAT core. Coverage excludes unaccounted incident connectors. -/

set_option autoImplicit false

namespace CPGCoreOccurrenceInterfaces
open CPGSATCore CPGCorePortPatchShape

variable {nv nc no : Nat}

structure Variable (I : Instance nv nc no) (v : Fin nv) where
  sign : Bool
  occurrence : Fin 3 → Fin no
  var_eq : ∀ i, I.var (occurrence i)=v
  port_eq : ∀ i, I.variablePort (occurrence i)=if sign then positiveSlots i else negativeSlots i
  covers : ∀ o, I.var o=v → ∃ i, occurrence i=o

namespace Variable
variable {I : Instance nv nc no} {v : Fin nv} (D : Variable I v)

theorem occurrence_injective : Function.Injective D.occurrence := by
  have hp : Function.Injective positiveSlots := by unfold Function.Injective; decide
  have hn : Function.Injective negativeSlots := by unfold Function.Injective; decide
  intro i j h
  have hh := congrArg I.variablePort h
  rw [D.port_eq,D.port_eq] at hh
  cases hs : D.sign
  · exact hn (by simpa only [hs,Bool.false_eq_true,ite_false] using hh)
  · exact hp (by simpa only [hs,ite_true] using hh)

end Variable

structure Clause (I : Instance nv nc no) (c : Fin nc) (r : Nat) where
  occurrence : Fin r → Fin no
  clause_eq : ∀ i, I.clause (occurrence i)=c
  slot_eq : ∀ i, (I.clausePort (occurrence i)).val=i.val
  bound : ∀ o, I.clause o=c → (I.clausePort o).val<r

namespace Clause
variable {I : Instance nv nc no} {c : Fin nc} {r : Nat} (D : Clause I c r)

theorem occurrence_injective : Function.Injective D.occurrence := by
  intro i j h
  apply Fin.ext
  have hh := congrArg (fun o => (I.clausePort o).val) h
  simpa only [D.slot_eq] using hh

theorem covers (o : Fin no) (ho : I.clause o=c) : ∃ i, D.occurrence i=o := by
  let i : Fin r := ⟨(I.clausePort o).val,D.bound o ho⟩
  refine ⟨i,I.clause_slots ?_⟩
  apply Prod.ext
  · exact (D.clause_eq i).trans ho.symm
  · apply Fin.ext
    exact D.slot_eq i

def dummy (i : Fin 3) (hi : r ≤ i.val) : I.Dummy :=
  ⟨(c,i),by
    intro o h
    have hc := congrArg Prod.fst h
    have hs := congrArg (fun p => (Prod.snd p).val) h
    have hb := D.bound o hc
    change (I.clausePort o).val=i.val at hs
    omega⟩

#print axioms occurrence_injective
#print axioms covers
#print axioms dummy

end Clause

#print axioms Variable.occurrence_injective

end CPGCoreOccurrenceInterfaces
