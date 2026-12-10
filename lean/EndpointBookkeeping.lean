import Mathlib

/-!
Arithmetic components of the endpoint argument. These theorems are conditional
on explicit charge hypotheses. They do not assert that arbitrary grid-path
representations satisfy those hypotheses; that geometric bridge remains to be
formalized, as does the reduction to the recognition language.
-/

set_option autoImplicit false

namespace CPGEndpointBookkeeping

theorem degree_three_charge_bound (a b usedA usedB : Nat)
    (ha : a ≤ 3) (hb : b ≤ 3)
    (hfullA : a = 3 → 2 ≤ usedA)
    (hfullB : b = 3 → 2 ≤ usedB)
    (hdegree : usedA + usedB ≤ 3) : a + b ≤ 5 := by
  omega

def rootFreeCapacity (v : Fin 13) : Nat :=
  if v = 0 then 0 else if v.val < 6 then 6 else 5

theorem total_root_free_capacity :
    (∑ v : Fin 13, rootFreeCapacity v) = 65 := by decide

theorem base_root_cannot_have_zero_charge (charge : Fin 13 → Nat)
    (total : (∑ v : Fin 13, charge v) = 66)
    (zero : charge 0 = 0)
    (high : ∀ v, v ≠ 0 → v.val < 6 → charge v ≤ 6)
    (low : ∀ v, 6 ≤ v.val → charge v ≤ 5) : False := by
  have bound (v : Fin 13) : charge v ≤ rootFreeCapacity v := by
    unfold rootFreeCapacity
    split_ifs with hzero hsmall
    · simpa [hzero] using zero.le
    · exact high v hzero hsmall
    · exact low v (by omega)
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => bound v)
  rw [total, total_root_free_capacity] at hsum
  omega

#print axioms degree_three_charge_bound
#print axioms total_root_free_capacity
#print axioms base_root_cannot_have_zero_charge

end CPGEndpointBookkeeping
