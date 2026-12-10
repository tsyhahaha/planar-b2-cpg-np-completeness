import PlanarNodeOrbits

/-! A first-hit arc between distinct darts on a permutation cycle. The arc is
constructed from an actual orbit; it is not an extra geometric assumption. -/

set_option autoImplicit false

namespace CPGPermutationCut
open Complexity Complexity.Planar CPGPlanarNodeOrbits

variable {n : Nat} {p : Fin n → Fin n} {a b : Fin n}

structure Cut (p : Fin n → Fin n) (a b : Fin n) where
  length : Nat
  positive : 0 < length
  hit : iterate p length a = b
  first : ∀ k, k < length → iterate p k a ≠ b

noncomputable def ofOrbit (hne : a ≠ b) (h : Orbit p a b) : Cut p a b := by
  classical
  let t := Nat.find h
  refine ⟨t,?_,Nat.find_spec h,?_⟩
  · by_contra hz
    have ht : t = 0 := by omega
    have hb : iterate p t a = b := Nat.find_spec h
    rw [ht] at hb
    exact hne hb
  · intro k hk
    exact Nat.find_min h hk

namespace Cut
variable (C : Cut p a b)

def Member (x : Fin n) : Prop := ∃ k, k < C.length ∧ iterate p k a = x

theorem member_a : C.Member a := ⟨0,C.positive,rfl⟩
theorem not_member_b : ¬ C.Member b := by
  rintro ⟨k,hk,he⟩
  exact C.first k hk he

theorem no_return {t : Nat} (ht : 0 < t) (htC : t ≤ C.length) : iterate p t a ≠ a := by
  intro h
  have earlier : iterate p (C.length-t) a = b := by
    calc
      iterate p (C.length-t) a = iterate p (C.length-t) (iterate p t a) := by rw [h]
      _ = iterate p (t+(C.length-t)) a := (iterate_add p t (C.length-t) a).symm
      _ = b := by rw [Nat.add_sub_of_le htC,C.hit]
  exact C.first (C.length-t) (by omega) earlier

theorem not_member_before_a {x : Fin n} (hx : p x = a) : ¬ C.Member x := by
  rintro ⟨k,hk,he⟩
  exact C.no_return (by omega : 0 < k+1) (by omega)
    (by rw [iterate_succ',he,hx])

theorem member_before_b (hp : Function.Injective p) {x : Fin n} (hx : p x = b) : C.Member x := by
  refine ⟨C.length-1,by have := C.positive; omega,?_⟩
  apply hp
  rw [←iterate_succ' p (C.length-1) a,show C.length-1+1=C.length by have := C.positive; omega,C.hit,hx]

theorem member_next (hp : Function.Injective p) {x : Fin n}
    (ha : p x ≠ a) (hb : p x ≠ b) : C.Member (p x) ↔ C.Member x := by
  constructor
  · rintro ⟨k,hk,he⟩
    have hk0 : 0 < k := by
      by_contra hn
      have hz : k = 0 := by omega
      rw [hz] at he
      exact ha he.symm
    refine ⟨k-1,by omega,?_⟩
    apply hp
    rw [←iterate_succ' p (k-1) a,show k-1+1=k by omega,he]
  · rintro ⟨k,hk,he⟩
    have ht : k+1 < C.length := by
      by_contra hn
      have eq : k+1=C.length := by omega
      apply hb
      rw [←he,←iterate_succ' p k a,eq,C.hit]
    exact ⟨k+1,ht,by rw [iterate_succ',he]⟩

theorem member_cmin (hp : Function.Injective p) {x : Fin n} (hx : C.Member x) :
    cmin p x = cmin p a := by
  obtain ⟨k,_,rfl⟩ := hx
  exact cmin_iterate hp a k

include C in
theorem endpoint_cmin (hp : Function.Injective p) : cmin p b = cmin p a := by
  rw [← C.hit]
  exact cmin_iterate hp a C.length

#print axioms no_return
#print axioms not_member_before_a
#print axioms member_before_b
#print axioms member_next
#print axioms endpoint_cmin

end Cut
#print axioms ofOrbit
end CPGPermutationCut
