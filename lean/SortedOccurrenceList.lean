import OccurrenceCycleAdjacency
import Mathlib.Data.List.Cycle

/-! The actual sorted-fiber permutation is the cyclic successor of its
enumeration list. The statement includes singleton fibers and requires no
arbitrary choice of a first occurrence for the cycle. -/

set_option autoImplicit false

namespace CPGSortedOccurrences

variable {O V : Type} [Fintype O] [LinearOrder O] [DecidableEq V]
variable (var : O → V)

def listing (v : V) : List O :=
  (List.finRange (count var v)).map fun i => enumeration var ⟨v,i⟩

theorem mem_listing (v : V) (o : O) : o ∈ listing var v ↔ var o=v := by
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact enumeration_variable var ⟨v,i⟩
  · intro h
    obtain ⟨i,rfl⟩ := fiber_enumeration var v o h
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem listing_sorted (v : V) : (listing var v).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [listing,List.length_map,List.length_finRange] at hi hj
  simp only [listing,List.getElem_map,List.getElem_finRange]
  exact (enumeration_order var v ⟨i,hi⟩ ⟨j,hj⟩).mpr hij

theorem listing_nodup (v : V) : (listing var v).Nodup := (listing_sorted var v).nodup

theorem listing_next (v : V) (o : O) (hv : var o=v) :
    (listing var v).next o ((mem_listing var v o).mpr hv) = permutation var o := by
  obtain ⟨i,rfl⟩ := fiber_enumeration var v o hv
  have hi : i.val < (listing var v).length := by simp [listing]
  have he : (listing var v)[i.val] = enumeration var ⟨v,i⟩ := by simp [listing]
  have hn := List.next_getElem (listing var v) (listing_nodup var v) i.val hi
  simp only [he] at hn
  rw [hn,permutation_enumeration]
  simp only [listing,List.length_map,List.length_finRange,List.getElem_map,List.getElem_finRange]
  congr 2
  apply Fin.ext
  rw [rotate_value]
  by_cases hs : i.val+1 < count var v
  · simp [hs,Nat.mod_eq_of_lt hs]
  · have hlast : i.val+1=count var v := by have := i.isLt; omega
    simp [hlast]

#print axioms mem_listing
#print axioms listing_sorted
#print axioms listing_next

end CPGSortedOccurrences
