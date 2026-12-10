import SortedClauseSemantics
import SATNormalizationCounts
import Mathlib.Data.Finset.Sort

/-! Computable enumeration of every actual literal of a pinned-source CNF.
Only valid slots are enumerated; no dummy occurrences or changed signs occur. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookSource
open Complexity.SAT Complexity.Planar.Comb

def rawParts (f : CNF) (r : Fin (f.length*3)) : Fin f.length × Fin 3 :=
  finProdFinEquiv.symm r

abbrev RawOccurrence (f : CNF) :=
  {r : Fin (f.length*3) // (rawParts f r).2.val < (sortedLiterals f[(rawParts f r).1]).length}

def occurrenceCount (f : CNF) : Nat := Fintype.card (RawOccurrence f)

def occurrenceOrder (f : CNF) : Fin (occurrenceCount f) ≃o RawOccurrence f :=
  Fintype.orderIsoFinOfCardEq (RawOccurrence f) rfl

def occurrenceParts (f : CNF) (o : Fin (occurrenceCount f)) : Fin f.length × Fin 3 :=
  rawParts f (occurrenceOrder f o).val

theorem occurrence_valid (f : CNF) (o : Fin (occurrenceCount f)) :
    (occurrenceParts f o).2.val < (sortedLiterals f[(occurrenceParts f o).1]).length :=
  (occurrenceOrder f o).property

def occurrenceLiteral (f : CNF) (o : Fin (occurrenceCount f)) : Literal :=
  (sortedLiterals f[(occurrenceParts f o).1])[(occurrenceParts f o).2.val]'(occurrence_valid f o)

def occurrenceAt (f : CNF) (j : Fin f.length) (k : Fin 3)
    (hk : k.val < (sortedLiterals f[j]).length) : Fin (occurrenceCount f) :=
  (occurrenceOrder f).symm ⟨finProdFinEquiv (j,k),by simpa [rawParts] using hk⟩

theorem occurrenceAt_parts (f : CNF) (j : Fin f.length) (k : Fin 3)
    (hk : k.val < (sortedLiterals f[j]).length) : occurrenceParts f (occurrenceAt f j k hk) = (j,k) := by
  calc
    occurrenceParts f (occurrenceAt f j k hk) = rawParts f (finProdFinEquiv (j,k)) :=
      congrArg (fun r : RawOccurrence f => rawParts f r.val)
        ((occurrenceOrder f).apply_symm_apply ⟨finProdFinEquiv (j,k),by simpa [rawParts] using hk⟩)
    _ = (j,k) := finProdFinEquiv.symm_apply_apply (j,k)

theorem occurrenceAt_literal (f : CNF) (j : Fin f.length) (k : Fin 3)
    (hk : k.val < (sortedLiterals f[j]).length) :
    occurrenceLiteral f (occurrenceAt f j k hk) = (sortedLiterals f[j])[k.val] := by
  simp [occurrenceLiteral,occurrenceAt_parts]

theorem occurrenceParts_injective (f : CNF) : Function.Injective (occurrenceParts f) := by
  intro a b h
  apply (occurrenceOrder f).injective
  apply Subtype.ext
  exact finProdFinEquiv.symm.injective h

theorem occurrenceLiteral_mem (f : CNF) (o : Fin (occurrenceCount f)) :
    occurrenceLiteral f o ∈ f[(occurrenceParts f o).1] :=
  (sorted_mem _ _).mp (List.getElem_mem (occurrence_valid f o))

structure Formula (K : Nat) (f : CNF) : Prop where
  shape : ∀ c ∈ f, Shape K c
  three : IsThreeCNF f

namespace Formula
variable {K : Nat} {f : CNF}

theorem literal_bound (F : Formula K f) (o : Fin (occurrenceCount f)) :
    (occurrenceLiteral f o).var < K :=
  (F.shape _ (List.getElem_mem (occurrenceParts f o).1.isLt)).2.1 _ (occurrenceLiteral_mem f o)

def satInput (F : Formula K f) : CPGSATNormalization.Input K f.length (occurrenceCount f) where
  source := {
    var o := ⟨(occurrenceLiteral f o).var,F.literal_bound o⟩
    clause o := (occurrenceParts f o).1
    positive o := (occurrenceLiteral f o).positive }
  slot o := (occurrenceParts f o).2
  slots_injective := occurrenceParts_injective f

theorem slot_coverage (F : Formula K f) (j : Fin f.length) (k : Fin 3)
    (hk : k.val < f[j].length) :
    ∃ o, F.satInput.source.clause o = j ∧ F.satInput.slot o = k := by
  have hk' : k.val < (sortedLiterals f[j]).length := by simpa only [sorted_length] using hk
  refine ⟨occurrenceAt f j k hk',?_,?_⟩
  · exact congrArg Prod.fst (occurrenceAt_parts f j k hk')
  · exact congrArg Prod.snd (occurrenceAt_parts f j k hk')

theorem satisfiable_iff (F : Formula K f) : F.satInput.source.Satisfiable ↔ Complexity.SAT.Satisfiable f := by
  constructor
  · rintro ⟨a,h⟩
    let assignment : Assignment := fun v => if hv : v < K then a ⟨v,hv⟩ else false
    refine ⟨assignment,(formula_true_iff assignment f).mpr ?_⟩
    intro j
    obtain ⟨o,hj,ha⟩ := h j
    change (occurrenceParts f o).1 = j at hj
    have ho := occurrence_valid f o
    have hall : ∃ k : Nat, ∃ hk : k < (sortedLiterals f[(occurrenceParts f o).1]).length,
        assignment (sortedLiterals f[(occurrenceParts f o).1])[k].var =
          (sortedLiterals f[(occurrenceParts f o).1])[k].positive := by
      refine ⟨(occurrenceParts f o).2.val,ho,?_⟩
      change assignment (occurrenceLiteral f o).var = (occurrenceLiteral f o).positive
      simpa only [satInput,assignment,dif_pos (F.literal_bound o)] using ha
    simpa only [hj] using hall
  · rintro ⟨a,ha⟩
    refine ⟨fun v => a v.val,fun j => ?_⟩
    obtain ⟨k,hk,hval⟩ := (formula_true_iff a f).mp ha j
    have hthree := F.three f[j] (List.getElem_mem j.isLt)
    have hk3 : k < 3 := by rw [sorted_length] at hk; omega
    let slot : Fin 3 := ⟨k,hk3⟩
    let o := occurrenceAt f j slot hk
    refine ⟨o,congrArg Prod.fst (occurrenceAt_parts f j slot hk),?_⟩
    change a (occurrenceLiteral f o).var = (occurrenceLiteral f o).positive
    simpa only [o,occurrenceAt_literal] using hval

#print axioms slot_coverage
#print axioms satisfiable_iff

end Formula

#print axioms occurrenceParts_injective
#print axioms occurrenceAt_literal

end CPGBookSource
