import NormalizedIncidenceRotation
import EdgeErasureRotation

/-! Recover the clause permutation from an actual paired source map. Prescribing
the full variable permutation forces all remaining node successors to stay on
clause darts; the resulting sourceMap is the given map, not a new embedding. -/

set_option autoImplicit false

namespace CPGPairedSourceRotation
open Complexity Complexity.Planar CPGNormalizedIncidenceRotation CPGEdgeErasureRotation

variable {n : Nat} (G : Hypermap (n*2)) (P : Equiv.Perm (Fin n))

theorem clause_iterate (C : Equiv.Perm (Fin n)) (k : Nat) (o : Fin n) :
    iterate (sourceMap P C).node k (dart o 1)=dart (iterate C k o) 1 := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    have hn : (sourceMap P C).node (dart o 1)=dart (C o) 1 := by
      simp [sourceMap,sourceNode,lift,dart]
    change iterate (sourceMap P C).node k ((sourceMap P C).node (dart o 1))=
      dart (iterate C k (C o)) 1
    rw [hn]
    exact ih (C o)

theorem clause_orbit (C : Equiv.Perm (Fin n)) (o p : Fin n) :
    CPGPlanarNodeOrbits.Orbit (sourceMap P C).node (dart o 1) (dart p 1) ↔
      CPGPlanarNodeOrbits.Orbit C o p := by
  constructor
  · rintro ⟨k,h⟩
    rw [clause_iterate] at h
    exact ⟨k,(dart_injective.mp h).1⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [clause_iterate,h]⟩

theorem exists_clause_permutation (he : IsGraphEdge G.edge)
    (hv : ∀ o, G.node (dart (P o) 0)=dart o 0) :
    ∃ C : Equiv.Perm (Fin n), sourceMap P C=G := by
  let cs : Fin n → Fin n := fun o => (finProdFinEquiv.symm (G.node (dart o 1))).1
  have hs (o : Fin n) : G.node (dart o 1)=dart (cs o) 1 := by
    obtain ⟨⟨p,t⟩,ht⟩ := finProdFinEquiv.surjective (G.node (dart o 1))
    fin_cases t
    · have hh := hm_node_inj G _ _ ((hv p).trans ht)
      have bad := (dart_injective.mp hh).2
      cases bad
    · have hc : cs o=p := by
        change (finProdFinEquiv.symm (G.node (dart o 1))).1=p
        rw [←ht,Equiv.symm_apply_apply]
      rw [hc]
      exact ht.symm
  have hi : Function.Injective cs := by
    intro o p h
    have hh : G.node (dart o 1)=G.node (dart p 1) := by rw [hs o,hs p,h]
    exact (dart_injective.mp (hm_node_inj G _ _ hh)).1
  let C : Equiv.Perm (Fin n) := Equiv.ofBijective cs ⟨hi,Finite.surjective_of_injective hi⟩
  have hC (o : Fin n) : C o=cs o := rfl
  refine ⟨C,?_⟩
  apply eq_of_edge_node
  · funext d
    apply Fin.ext
    exact (source_edge_pairing P C d).trans (he d).symm
  · funext d
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
    fin_cases s
    · have h := hv (P.symm o)
      simpa [sourceMap,sourceNode,lift,dart] using h.symm
    · simpa [sourceMap,sourceNode,lift,dart,hC] using (hs o).symm

#print axioms exists_clause_permutation
#print axioms clause_orbit

end CPGPairedSourceRotation
