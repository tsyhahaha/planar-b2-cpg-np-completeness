import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
An abstract selected-contact system extracted from a CPG representation:
each graph edge chooses one contact, symmetrically; each path has two distinct
endpoints; a contact belongs to an endpoint of at least one participating path;
and distinct paths use disjoint grid directions. This file assembles the local
direction bound into global edge counting. The extraction from polygonal paths
is not yet formalized, so this is not a complete geometric theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGAssignedContact

abbrev Point := Int × Int

structure Model (n : Nat) where
  adj : Fin n → Fin n → Bool
  no_loop : ∀ v, adj v v = false
  symmetric : ∀ v w, adj v w = adj w v
  endpoint : Fin n → Bool → Point
  distinct : ∀ v, endpoint v false ≠ endpoint v true
  contact : Fin n → Fin n → Point
  contact_symmetric : ∀ v w, adj v w = true → contact v w = contact w v
  covered : ∀ v w, adj v w = true →
    (∃ b, contact v w = endpoint v b) ∨ (∃ b, contact v w = endpoint w b)
  dirs : Fin n → Point → Finset (Fin 4)
  disjoint : ∀ p, ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
    (fun v => dirs v p)
  endpoint_card : ∀ v b, (dirs v (endpoint v b)).card = 1
  neighbor_card : ∀ v w, adj v w = true →
    (dirs w (contact v w)).card =
      if (∃ b, contact v w = endpoint w b) then 1 else 2

namespace Model

variable {n : Nat} (R : Model n)

def assigned (v : Fin n) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun w => R.adj v w = true ∧ R.contact v w = R.endpoint v b)

def localCharge (v : Fin n) (b : Bool) : Nat :=
  ∑ w ∈ R.assigned v b, (R.dirs w (R.endpoint v b)).card

def vertexCharge (v : Fin n) : Nat := R.localCharge v false + R.localCharge v true

def pairCharge (v w : Fin n) : Nat :=
  if R.adj v w = true ∧ (∃ b, R.contact v w = R.endpoint v b)
  then (R.dirs w (R.contact v w)).card else 0

theorem local_capacity (v : Fin n) (b : Bool) : R.localCharge v b ≤ 3 := by
  let d := fun w => R.dirs w (R.endpoint v b)
  have all : (∑ w : Fin n, (d w).card) ≤ 4 := by
    calc
      (∑ w : Fin n, (d w).card) = (Finset.univ.biUnion d).card :=
        (Finset.card_biUnion (R.disjoint (R.endpoint v b))).symm
      _ ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
      _ = 4 := by simp
  have er := Finset.sum_erase_add Finset.univ (fun w => (d w).card)
    (Finset.mem_univ v)
  have own : (d v).card = 1 := R.endpoint_card v b
  have sub : R.assigned v b ⊆ Finset.univ.erase v := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2.1
    have ne : w ≠ v := by
      intro he
      subst w
      simpa [R.no_loop v] using h
    simp [ne]
  have bound := Finset.sum_le_sum_of_subset (f := fun w => (d w).card) sub
  change (∑ w ∈ R.assigned v b, (d w).card) ≤ 3
  omega

theorem vertex_capacity (v : Fin n) : R.vertexCharge v ≤ 6 := by
  have a := R.local_capacity v false
  have b := R.local_capacity v true
  unfold vertexCharge
  omega

theorem assigned_disjoint (v : Fin n) :
    Disjoint (R.assigned v false) (R.assigned v true) := by
  apply Finset.disjoint_left.mpr
  intro w hf ht
  have f := (Finset.mem_filter.mp hf).2.2
  have t := (Finset.mem_filter.mp ht).2.2
  exact R.distinct v (f.symm.trans t)

theorem assigned_card_bound (v : Fin n) :
    (R.assigned v false).card + (R.assigned v true).card ≤
      (Finset.univ.filter (fun w => R.adj v w = true)).card := by
  rw [← Finset.card_union_of_disjoint (R.assigned_disjoint v)]
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_union.mp hw with h | h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp h).2.1⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp h).2.1⟩

theorem full_charge_two_neighbors (v : Fin n) (b : Bool)
    (hf : R.localCharge v b = 3) : 2 ≤ (R.assigned v b).card := by
  have bound : R.localCharge v b ≤ (R.assigned v b).card * 2 := by
    unfold localCharge
    calc
      (∑ w ∈ R.assigned v b, (R.dirs w (R.endpoint v b)).card) ≤
          ∑ _ ∈ R.assigned v b, 2 := by
        apply Finset.sum_le_sum
        intro w hw
        have h := (Finset.mem_filter.mp hw).2
        rw [← h.2, R.neighbor_card v w h.1]
        split_ifs <;> omega
      _ = (R.assigned v b).card * 2 := by simp
  omega

theorem low_degree_capacity (v : Fin n)
    (hdeg : (Finset.univ.filter (fun w => R.adj v w = true)).card ≤ 3) :
    R.vertexCharge v ≤ 5 := by
  have a := R.local_capacity v false
  have b := R.local_capacity v true
  have total := R.assigned_card_bound v
  by_contra h
  have fa : R.localCharge v false = 3 := by unfold vertexCharge at h; omega
  have fb : R.localCharge v true = 3 := by unfold vertexCharge at h; omega
  have ca := R.full_charge_two_neighbors v false fa
  have cb := R.full_charge_two_neighbors v true fb
  omega

theorem pair_charge_sum (v w : Fin n) :
    R.pairCharge v w + R.pairCharge w v = if R.adj v w = true then 2 else 0 := by
  by_cases h : R.adj v w = true
  · have hs : R.adj w v = true := (R.symmetric w v).trans h
    have hc := R.contact_symmetric v w h
    have cover := R.covered v w h
    unfold pairCharge
    rw [if_pos h]
    rw [R.neighbor_card v w h, R.neighbor_card w v hs]
    simp only [h, hs, true_and, ← hc]
    rcases cover with a | b
    · by_cases other : ∃ b, R.contact v w = R.endpoint w b
      · simp [a,other]
      · simp [a,other]
    · by_cases other : ∃ b, R.contact v w = R.endpoint v b
      · simp [b,other]
      · simp [b,other]
  · have hs : ¬ R.adj w v = true := by simpa [R.symmetric w v] using h
    simp [pairCharge,h,hs]

theorem pair_charge_split (v w : Fin n) :
    R.pairCharge v w =
      (if w ∈ R.assigned v false then (R.dirs w (R.endpoint v false)).card else 0) +
      (if w ∈ R.assigned v true then (R.dirs w (R.endpoint v true)).card else 0) := by
  have ex : (∃ b, R.contact v w = R.endpoint v b) ↔
      R.contact v w = R.endpoint v false ∨ R.contact v w = R.endpoint v true := by
    constructor
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  by_cases ha : R.adj v w = true
  · by_cases hf : R.contact v w = R.endpoint v false
    · have ht : R.contact v w ≠ R.endpoint v true := by
        intro h
        exact R.distinct v (hf.symm.trans h)
      simp [pairCharge,assigned,ha,ex,hf,ht,R.distinct v]
    · by_cases ht : R.contact v w = R.endpoint v true
      · simp [pairCharge,assigned,ha,ex,hf,ht,Ne.symm (R.distinct v)]
      · simp [pairCharge,assigned,ha,ex,hf,ht]
  · simp [pairCharge,assigned,ha]

theorem vertex_charge_eq_sum (v : Fin n) :
    R.vertexCharge v = ∑ w : Fin n, R.pairCharge v w := by
  simp_rw [R.pair_charge_split]
  rw [Finset.sum_add_distrib]
  simp [vertexCharge,localCharge,assigned,Finset.sum_filter]

theorem global_charge_identity :
    (∑ v : Fin n, R.vertexCharge v) =
      ∑ v : Fin n, ∑ w : Fin n, if R.adj v w = true then 1 else 0 := by
  let q := ∑ v : Fin n, ∑ w : Fin n, R.pairCharge v w
  let degreeSum := ∑ v : Fin n, ∑ w : Fin n, if R.adj v w = true then 1 else 0
  have swapped : (∑ v : Fin n, ∑ w : Fin n, R.pairCharge w v) = q := by
    exact Finset.sum_comm
  have hdouble : q + q = degreeSum + degreeSum := by
    calc
      q + q = ∑ v : Fin n, ∑ w : Fin n,
          (R.pairCharge v w + R.pairCharge w v) := by
        simp only [Finset.sum_add_distrib]
        rw [swapped]
      _ = ∑ v : Fin n, ∑ w : Fin n, (if R.adj v w = true then 2 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        exact R.pair_charge_sum v w
      _ = degreeSum + degreeSum := by
        have h (v w : Fin n) : (if R.adj v w = true then 2 else 0) =
            (if R.adj v w = true then 1 else 0) +
            (if R.adj v w = true then 1 else 0) := by split_ifs <;> rfl
        simp_rw [h,Finset.sum_add_distrib]
        rfl
  simp_rw [R.vertex_charge_eq_sum]
  change q = degreeSum
  omega

def baseEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5),
   (0,6),(1,6),(3,6),(0,7),(2,7),(5,7),(0,8),(3,8),(5,8),
   (1,9),(2,9),(4,9),(1,10),(3,10),(4,10),(2,11),(4,11),(5,11),
   (3,12),(4,12),(5,12)]

def baseAdj (v w : Fin 13) : Bool :=
  baseEdges.contains (min v.val w.val, max v.val w.val)

theorem base_degree_sum :
    (∑ v : Fin 13, ∑ w : Fin 13, if baseAdj v w = true then 1 else 0) = 66 := by
  decide

theorem base_low_degrees : ∀ v : Fin 13, 6 ≤ v.val →
    (Finset.univ.filter (fun w => baseAdj v w = true)).card = 3 := by decide

def baseRootFreeCapacity (v : Fin 13) : Nat :=
  if v = 0 then 0 else if v.val < 6 then 6 else 5

theorem base_root_free_capacity_sum :
    (∑ v : Fin 13, baseRootFreeCapacity v) = 65 := by decide

theorem base_root_has_assigned_endpoint (R : Model 13) (hshape : R.adj = baseAdj) :
    ∃ w b, R.adj 0 w = true ∧ R.contact 0 w = R.endpoint 0 b := by
  by_contra none
  have zero : R.vertexCharge 0 = 0 := by
    rw [R.vertex_charge_eq_sum]
    apply Finset.sum_eq_zero
    intro w _
    unfold pairCharge
    split_ifs with h
    · obtain ⟨ha,b,hb⟩ := h
      exact False.elim (none ⟨w,b,ha,hb⟩)
    · rfl
  have bound (v : Fin 13) : R.vertexCharge v ≤ baseRootFreeCapacity v := by
    unfold baseRootFreeCapacity
    split_ifs with hz hh
    · simpa [hz] using zero.le
    · exact R.vertex_capacity v
    · apply R.low_degree_capacity v
      rw [hshape,base_low_degrees v (by omega)]
  have total := R.global_charge_identity
  rw [hshape,base_degree_sum] at total
  have upper := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => bound v)
  rw [total,base_root_free_capacity_sum] at upper
  omega

#print axioms local_capacity
#print axioms low_degree_capacity
#print axioms pair_charge_sum
#print axioms global_charge_identity
#print axioms base_root_has_assigned_endpoint

end Model
end CPGAssignedContact
