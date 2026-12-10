import Mathlib

/-!
Local geometric resource counting, without a bend bound.
At a point of a grid-path representation, distinct paths use disjoint subsets
of the four incident grid directions. An endpoint uses one direction. Charging
an endpoint 1 for another endpoint and 2 for an interior path is therefore
exactly charging the number of directions used by the other path.

This file proves the local finite-set consequence. Constructing these direction
sets from arbitrary geometric paths and assembling the global edge charges
remain separate obligations. No NP-completeness theorem is asserted here.
-/

set_option autoImplicit false

namespace CPGContactCapacity

variable {V : Type} [DecidableEq V]

theorem direction_sum_le_four (s : Finset V) (dirs : V → Finset (Fin 4))
    (hd : (s : Set V).PairwiseDisjoint dirs) :
    (∑ v ∈ s, (dirs v).card) ≤ 4 := by
  calc
    (∑ v ∈ s, (dirs v).card) = (s.biUnion dirs).card :=
      (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
    _ = 4 := by decide

theorem endpoint_neighbor_capacity (s : Finset V) (v : V)
    (dirs : V → Finset (Fin 4)) (hv : v ∈ s)
    (hd : (s : Set V).PairwiseDisjoint dirs) (hend : (dirs v).card = 1) :
    (∑ w ∈ s.erase v, (dirs w).card) ≤ 3 := by
  have bound := direction_sum_le_four s dirs hd
  have split := Finset.sum_erase_add s (fun w => (dirs w).card) hv
  rw [hend] at split
  omega

theorem selected_neighbor_capacity (s t : Finset V) (v : V)
    (dirs : V → Finset (Fin 4)) (hv : v ∈ s)
    (hd : (s : Set V).PairwiseDisjoint dirs) (hend : (dirs v).card = 1)
    (ht : t ⊆ s.erase v) : (∑ w ∈ t, (dirs w).card) ≤ 3 := by
  exact (Finset.sum_le_sum_of_subset ht).trans
    (endpoint_neighbor_capacity s v dirs hv hd hend)

theorem full_charge_uses_two_edges (t : Finset V) (weight : V → Nat)
    (hw : ∀ v ∈ t, weight v ≤ 2) (hfull : (∑ v ∈ t, weight v) = 3) :
    2 ≤ t.card := by
  have bound : (∑ v ∈ t, weight v) ≤ t.card * 2 := by
    calc
      (∑ v ∈ t, weight v) ≤ ∑ _ ∈ t, 2 := Finset.sum_le_sum hw
      _ = t.card * 2 := by simp
  omega

#print axioms direction_sum_le_four
#print axioms endpoint_neighbor_capacity
#print axioms selected_neighbor_capacity
#print axioms full_charge_uses_two_edges

end CPGContactCapacity
