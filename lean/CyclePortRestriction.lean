import MultiportBoundary

/-! Restrict an actual permutation to a closed, explicitly indexed set of
ports. The induced order is forced by the original permutation. -/

set_option autoImplicit false

namespace CPGCyclePortRestriction
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMultiportBoundary

structure Restriction {n r : Nat} (C : Equiv.Perm (Fin n)) (A : Ports n r) where
  order : Equiv.Perm (Fin r)
  step : ∀ i, C (A.dart i)=A.dart (order i)
  rotate : ∀ x, A.index (C x)=(A.index x).map order

noncomputable def restrict {n r : Nat} (C : Equiv.Perm (Fin n)) (A : Ports n r)
    (closed : ∀ i, ∃ j, A.dart j=C (A.dart i)) : Restriction C A := by
  let cs : Fin r → Fin r := fun i => Classical.choose (closed i)
  have hcs (i : Fin r) : A.dart (cs i)=C (A.dart i) := Classical.choose_spec (closed i)
  have hi : Function.Injective cs := by
    intro i j hij
    apply A.injective
    apply C.injective
    rw [←hcs i,←hcs j,hij]
  let R : Equiv.Perm (Fin r) := Equiv.ofBijective cs ⟨hi,Finite.surjective_of_injective hi⟩
  have hs (i : Fin r) : C (A.dart i)=A.dart (R i) := (hcs i).symm
  refine ⟨R,hs,?_⟩
  intro x
  cases hx : A.index x with
  | some i =>
    rw [←A.dart_of_index hx,hs,A.index_dart]
    rfl
  | none =>
    cases hy : A.index (C x) with
    | none => rfl
    | some i =>
      have ht : A.dart (R.symm i)=x := by
        apply C.injective
        rw [hs,Equiv.apply_symm_apply,A.dart_of_index hy]
      have hz := A.index_dart (R.symm i)
      rw [ht,hx] at hz
      contradiction

namespace Restriction
variable {n r : Nat} {C : Equiv.Perm (Fin n)} {A : Ports n r} (R : Restriction C A)

theorem iterate_dart (k : Nat) (i : Fin r) :
    A.dart (iterate R.order k i)=iterate C k (A.dart i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [iterate,R.step]
    exact ih (R.order i)

theorem orbit_iff (i j : Fin r) :
    Orbit R.order i j ↔ Orbit C (A.dart i) (A.dart j) := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [←R.iterate_dart,hk]⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,A.injective ?_⟩
    rw [R.iterate_dart,hk]

theorem no_fixed (hr : 1<r) (same : ∀ i j, Orbit C (A.dart i) (A.dart j))
    (i : Fin r) : R.order i≠i := by
  intro hfix
  have hiter (k : Nat) : iterate R.order k i=i := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [iterate,hfix] using ih
  have hj (j : Fin r) : i=j := by
    obtain ⟨k,hk⟩ := (R.orbit_iff i j).mpr (same i j)
    exact (hiter k).symm.trans hk
  have h0 := congrArg Fin.val (hj ⟨0,by omega⟩)
  have h1 := congrArg Fin.val (hj ⟨1,by omega⟩)
  change i.val=0 at h0
  change i.val=1 at h1
  omega

end Restriction

#print axioms restrict
#print axioms Restriction.orbit_iff
#print axioms Restriction.no_fixed

end CPGCyclePortRestriction
