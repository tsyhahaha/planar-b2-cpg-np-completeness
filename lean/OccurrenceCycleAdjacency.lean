import SortedOccurrenceCycle

/-! Adjacency and wrap-around for the actual sorted occurrence permutation.
These facts provide empty intervals for the variable-box routing proof. -/

set_option autoImplicit false

namespace CPGSortedOccurrences

variable {O V : Type} [Fintype O] [LinearOrder O] [DecidableEq V]
variable (var : O → V)

theorem enumeration_le (v : V) (i j : Fin (count var v)) :
    enumeration var ⟨v,i⟩ ≤ enumeration var ⟨v,j⟩ ↔ i ≤ j :=
  (fiberOrder var v).le_iff_le

theorem fiber_enumeration (v : V) (o : O) (hv : var o = v) :
    ∃ i : Fin (count var v), enumeration var ⟨v,i⟩ = o := by
  refine ⟨(fiberOrder var v).symm ⟨o,hv⟩, ?_⟩
  exact congrArg Subtype.val ((fiberOrder var v).apply_symm_apply ⟨o,hv⟩)

theorem permutation_enumeration (v : V) (i : Fin (count var v)) :
    permutation var (enumeration var ⟨v,i⟩) =
      enumeration var ⟨v,finRotate (count var v) i⟩ := by
  rw [permutation_apply,Equiv.symm_apply_apply]
  rfl

theorem rotate_value {n : Nat} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last n
    · subst i
      simp
    · have hv := Fin.val_lt_last hi
      simp [hi,show i.val + 1 < n + 1 by omega]

theorem consecutive_empty (v : V) (i j : Fin (count var v))
    (hstep : j.val = i.val + 1) :
    ¬ ∃ p : O, var p = v ∧ enumeration var ⟨v,i⟩ < p ∧
      p < enumeration var ⟨v,j⟩ := by
  rintro ⟨p,hv,hleft,hright⟩
  obtain ⟨k,rfl⟩ := fiber_enumeration var v p hv
  have hleft' := (enumeration_order var v i k).mp hleft
  have hright' := (enumeration_order var v k j).mp hright
  simp only [Fin.lt_def] at hleft' hright'
  omega

/-- Every step is either an increasing consecutive pair or the last-to-first
wrap. The second alternative includes singleton variable fibers. -/
theorem permutation_step (o : O) :
    (o < permutation var o ∧
      ¬ ∃ p : O, var p = var o ∧ o < p ∧ p < permutation var o) ∨
    (∀ p : O, var p = var o → permutation var o ≤ p ∧ p ≤ o) := by
  obtain ⟨i,hi⟩ := fiber_enumeration var (var o) o rfl
  have hp := permutation_enumeration var (var o) i
  rw [hi] at hp
  have hrot := rotate_value i
  by_cases hn : i.val + 1 < count var (var o)
  · have hr : (finRotate (count var (var o)) i).val = i.val + 1 := by
      simpa [hn] using hrot
    left
    constructor
    · have hs := (enumeration_order var (var o) i (finRotate (count var (var o)) i)).mpr
        (by simp only [Fin.lt_def]; omega)
      simpa only [hi,← hp] using hs
    · simpa only [hi,← hp] using
        consecutive_empty var (var o) i (finRotate (count var (var o)) i) hr
  · have hr : (finRotate (count var (var o)) i).val = 0 := by
      simpa [hn] using hrot
    right
    intro p hv
    obtain ⟨j,hj⟩ := fiber_enumeration var (var o) p hv
    constructor
    · have hs := (enumeration_le var (var o) (finRotate (count var (var o)) i) j).mpr
        (by simp only [Fin.le_def]; omega)
      simpa only [hj,← hp] using hs
    · have hs := (enumeration_le var (var o) j i).mpr
        (by have := j.isLt; simp only [Fin.le_def]; omega)
      simpa only [hj,hi] using hs

#print axioms consecutive_empty
#print axioms permutation_step

end CPGSortedOccurrences
