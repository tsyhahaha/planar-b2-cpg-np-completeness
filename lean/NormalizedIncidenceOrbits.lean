import NormalizedIncidenceNodeCounts

/-! Exact node orbits of the occurrence-expanded map. The node labels identify
individual variable copies and implication clauses, and original clause cycles.
-/

set_option autoImplicit false

namespace CPGNormalizedIncidenceOrbits
open Complexity Complexity.Planar CPGPlanarNodeOrbits
open CPGNormalizedIncidenceRotation CPGNormalizedIncidenceNodeCounts

variable {n : Nat} (P C : Equiv.Perm (Fin n))
local notation "H" => expandedMap P C

def representative : Fin n ⊕ (Fin n ⊕ Fin n) → Fin (n*6)
  | .inl o => dart o 1
  | .inr (.inl o) => dart o 0
  | .inr (.inr o) => dart o 3

theorem to_representative (d : Fin (n*6)) :
    Orbit (H).node d (representative (nodeLabel P C d)) := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  fin_cases s
  · exact ⟨0,by simp [iterate,representative,nodeLabel,dart]⟩
  · have hs (x : Fin n) : Orbit (H).node (dart x 1) (dart (C x) 1) :=
      ⟨1,clause_successor P C x⟩
    obtain ⟨k,_,hk⟩ := cmin_mem (p:=C) o
    simpa [nodeLabel,representative,dart] using
      orbit_simulation C (H).node (fun x => dart x 1) hs ⟨k,hk⟩
  · exact ⟨1,by simp [iterate,representative,nodeLabel,expandedMap,expandedNode,lift,dart]⟩
  · exact ⟨0,by simp [iterate,representative,nodeLabel,dart]⟩
  · exact ⟨1,by simp [iterate,representative,nodeLabel,expandedMap,expandedNode,lift,dart]⟩
  · exact ⟨2,by simp [iterate,representative,nodeLabel,expandedMap,expandedNode,lift,dart]⟩

theorem node_orbit_iff_label (x y : Fin (n*6)) :
    Orbit (H).node x y ↔ nodeLabel P C x=nodeLabel P C y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant (H).node (nodeLabel P C) (nodeLabel_step P C) k x).symm
  · intro h
    have hx := to_representative P C x
    have hy := orbit_symm (hm_node_inj H) (to_representative P C y)
    rw [←h] at hy
    exact orbit_trans (H).node hx hy

#print axioms to_representative
#print axioms node_orbit_iff_label

end CPGNormalizedIncidenceOrbits
