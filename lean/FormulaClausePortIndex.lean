import FormulaOccurrenceCounts
import MultiportBoundary

/-! Each actual source clause has an exact port index given by its original
literal slot. The selector enumerates every real occurrence exactly once. -/

set_option autoImplicit false

namespace CPGFormulaClausePortIndex
open Complexity.SAT Complexity.Planar.Comb CPGBookSource CPGMultiportBoundary

variable {K : Nat} {f : CNF} (F : Formula K f) (j : Fin f.length)

theorem slot_bound (x : Fin (occurrenceCount f)) (hx : F.satInput.source.clause x=j) :
    (F.satInput.slot x).val<f[j].length := by
  change (occurrenceParts f x).1=j at hx
  simpa only [Formula.satInput,sorted_length,hx] using occurrence_valid f x

def index (x : Fin (occurrenceCount f)) : Option (Fin f[j].length) :=
  if hx : F.satInput.source.clause x=j then some ⟨(F.satInput.slot x).val,slot_bound F j x hx⟩ else none

theorem index_spec (x : Fin (occurrenceCount f)) (i : Fin f[j].length) :
    index F j x=some i ↔ F.clauseOccurrence j i=x := by
  unfold index
  split
  next hx =>
    simp only [Option.some.injEq]
    constructor
    · intro hi
      apply F.satInput.slots_injective
      apply Prod.ext
      · exact (F.clauseOccurrence_clause j i).trans hx.symm
      · apply Fin.ext
        rw [F.clauseOccurrence_slot]
        exact (congrArg Fin.val hi).symm
    · intro hi
      apply Fin.ext
      change (F.satInput.slot x).val=i.val
      rw [←hi,F.clauseOccurrence_slot]
  next hx =>
    constructor
    · intro hi; cases hi
    · intro hi
      exact False.elim (hx (by rw [←hi,F.clauseOccurrence_clause]))

def occurrencePorts : Ports (occurrenceCount f) f[j].length where
  dart := F.clauseOccurrence j
  index := index F j
  index_spec := index_spec F j

theorem covers (x : Fin (occurrenceCount f)) (hx : F.satInput.source.clause x=j) :
    ∃ i, (occurrencePorts F j).dart i=x := by
  refine ⟨⟨(F.satInput.slot x).val,slot_bound F j x hx⟩,?_⟩
  apply (occurrencePorts F j).dart_of_index
  simp [occurrencePorts,index,hx]

#print axioms index_spec
#print axioms covers

end CPGFormulaClausePortIndex
