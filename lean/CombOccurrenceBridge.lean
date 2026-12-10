import BookFormulaBridge

/-! Exact identification of the actual sorted book occurrences with the pinned
Comb source's flattened, unsorted occurrences. Bottom-page slot reversal is
explicit. This is an indexing bridge, not yet an angular-order or planarity
theorem. -/

set_option autoImplicit false

namespace CPGBookSource
open Complexity.SAT Complexity.Planar.Comb

def originalSlot (c : Complexity.SAT.Clause) (k : Nat) : Nat :=
  if sideOf c then k else c.length - 1 - k

theorem originalSlot_lt (c : Complexity.SAT.Clause) {k : Nat} (hk : k < c.length) :
    originalSlot c k < c.length := by
  unfold originalSlot
  split_ifs <;> omega

theorem originalSlot_involutive (c : Complexity.SAT.Clause) {k : Nat}
    (hk : k < c.length) : originalSlot c (originalSlot c k) = k := by
  unfold originalSlot
  split_ifs <;> omega

theorem sorted_literal_original (c : Complexity.SAT.Clause) (k : Nat)
    (hk : k < (sortedLiterals c).length) :
    (sortedLiterals c)[k] = c[originalSlot c k]'(originalSlot_lt c (by simpa [sorted_length] using hk)) := by
  cases hs : sideOf c <;> simp [sortedLiterals,originalSlot,hs,List.getElem_reverse]

def combOccurrence (f : CNF) (o : Fin (occurrenceCount f)) : Fin (nM f) :=
  ⟨off f (occurrenceParts f o).1.val +
    originalSlot f[(occurrenceParts f o).1] (occurrenceParts f o).2.val,
    off_add_lt f _ _ (occurrenceParts f o).1.isLt (by
      rw [kl_of_lt f _ (occurrenceParts f o).1.isLt]
      apply originalSlot_lt
      simpa only [sorted_length] using occurrence_valid f o)⟩

theorem combOccurrence_parts (f : CNF) (o : Fin (occurrenceCount f)) :
    oj f (combOccurrence f o).val = (occurrenceParts f o).1.val ∧
    ot f (combOccurrence f o).val =
      originalSlot f[(occurrenceParts f o).1] (occurrenceParts f o).2.val := by
  apply occ_eq f _ _ (occurrenceParts f o).1.isLt
  rw [kl_of_lt f _ (occurrenceParts f o).1.isLt]
  apply originalSlot_lt
  simpa only [sorted_length] using occurrence_valid f o

theorem combOccurrence_injective (f : CNF) : Function.Injective (combOccurrence f) := by
  intro a b hab
  have ea := combOccurrence_parts f a
  have eb := combOccurrence_parts f b
  have hj : (occurrenceParts f a).1 = (occurrenceParts f b).1 := by
    apply Fin.ext
    rw [← ea.1, ← eb.1, hab]
  apply occurrenceParts_injective f
  refine Prod.ext hj (Fin.ext ?_)
  have ht : originalSlot f[(occurrenceParts f a).1] (occurrenceParts f a).2.val =
      originalSlot f[(occurrenceParts f a).1] (occurrenceParts f b).2.val := by
    simpa only [hj] using ea.2.symm.trans ((congrArg (fun e : Fin (nM f) => ot f e.val) hab).trans eb.2)
  have ha : (occurrenceParts f a).2.val < f[(occurrenceParts f a).1].length := by
    simpa only [sorted_length] using occurrence_valid f a
  have hb : (occurrenceParts f b).2.val < f[(occurrenceParts f a).1].length := by
    simpa only [hj,sorted_length] using occurrence_valid f b
  have he := congrArg (originalSlot f[(occurrenceParts f a).1]) ht
  simpa only [originalSlot_involutive _ ha,originalSlot_involutive _ hb] using he

theorem combOccurrence_literal (f : CNF) (o : Fin (occurrenceCount f)) :
    occurrenceLiteral f o =
      (cl f (oj f (combOccurrence f o).val))[ot f (combOccurrence f o).val]'
        ((occ_spec f _ (combOccurrence f o).isLt).2.1) := by
  have parts := combOccurrence_parts f o
  simp only [parts.1, parts.2, cl_eq (occurrenceParts f o).1.isLt]
  exact sorted_literal_original _ _ (occurrence_valid f o)

theorem combOccurrence_variable (f : CNF) (o : Fin (occurrenceCount f)) :
    vr f (oj f (combOccurrence f o).val) (ot f (combOccurrence f o).val) =
      (occurrenceLiteral f o).var := by
  rw [combOccurrence_literal]
  unfold vr
  rw [List.getElem?_eq_getElem ((occ_spec f _ (combOccurrence f o).isLt).2.1)]
  rfl

theorem combOccurrence_side (f : CNF) (o : Fin (occurrenceCount f)) :
    isTop f (oj f (combOccurrence f o).val) = sideOf f[(occurrenceParts f o).1] := by
  rw [(combOccurrence_parts f o).1,isTop_eq (occurrenceParts f o).1.isLt]
  rfl

namespace Formula
variable {K : Nat} {f : CNF}

theorem combOccurrence_surjective (F : Formula K f) : Function.Surjective (combOccurrence f) := by
  intro e
  have hs := occ_spec f e.val e.isLt
  let j : Fin f.length := ⟨oj f e.val,hs.1⟩
  have ht : ot f e.val < f[j].length := by
    change ot f e.val < f[oj f e.val].length
    simpa only [kl_of_lt f _ hs.1] using hs.2.1
  have hk : originalSlot f[j] (ot f e.val) < f[j].length := originalSlot_lt _ ht
  have h3 : f[j].length ≤ 3 := F.three _ (List.getElem_mem j.isLt)
  let k : Fin 3 := ⟨originalSlot f[j] (ot f e.val),by omega⟩
  have hks : k.val < (sortedLiterals f[j]).length := by simpa only [sorted_length] using hk
  refine ⟨occurrenceAt f j k hks,?_⟩
  apply Fin.ext
  apply occ_ext f (combOccurrence f _).isLt e.isLt
  · rw [(combOccurrence_parts f _).1,occurrenceAt_parts]
  · rw [(combOccurrence_parts f _).2]
    simpa only [occurrenceAt_parts,k] using originalSlot_involutive f[j] ht

noncomputable def combOccurrenceEquiv (F : Formula K f) :
    Fin (occurrenceCount f) ≃ Fin (nM f) :=
  Equiv.ofBijective (combOccurrence f) ⟨combOccurrence_injective f,F.combOccurrence_surjective⟩

theorem occurrenceCount_eq_nM (F : Formula K f) : occurrenceCount f = nM f := by
  simpa only [Fintype.card_fin] using Fintype.card_congr F.combOccurrenceEquiv

end Formula

#print axioms combOccurrence_parts
#print axioms combOccurrence_injective
#print axioms combOccurrence_literal
#print axioms combOccurrence_variable
#print axioms combOccurrence_side
#print axioms Formula.combOccurrence_surjective
#print axioms Formula.occurrenceCount_eq_nM

end CPGBookSource
