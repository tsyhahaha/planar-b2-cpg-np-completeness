import PlanarNodeOrbits

/-! A finite decreasing-rank certificate gives exact endpoint/node orbits.
All finite data are checked inside Lean, rather than trusting a generator. -/

set_option autoImplicit false

namespace CPGFiniteMapNodes
open Complexity Complexity.Planar CPGPlanarNodeOrbits

theorem orbit_root {n v : Nat} (Q : Hypermap n) (ends : Fin n → Fin v)
    (root : Fin v → Fin n) (rank : Fin n → Nat)
    (hinv : ∀ x, ends (Q.node x)=ends x)
    (hz : ∀ x, rank x=0 → x=root (ends x))
    (hs : ∀ x, 0<rank x → rank (Q.node x)<rank x) (x : Fin n) :
    Orbit Q.node x (root (ends x)) := by
  have aux : ∀ k, ∀ y, rank y=k → Orbit Q.node y (root (ends y)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y hy
      by_cases h0 : rank y=0
      · exact ⟨0,hz y h0⟩
      · have hlt := hs y (by omega)
        have ho := ih (rank (Q.node y)) (by omega) (Q.node y) rfl
        rw [hinv y] at ho
        exact orbit_trans Q.node ⟨1,rfl⟩ ho
  exact aux (rank x) x rfl

theorem orbit_iff_ends {n v : Nat} (Q : Hypermap n) (ends : Fin n → Fin v)
    (root : Fin v → Fin n) (rank : Fin n → Nat)
    (hinv : ∀ x, ends (Q.node x)=ends x)
    (hz : ∀ x, rank x=0 → x=root (ends x))
    (hs : ∀ x, 0<rank x → rank (Q.node x)<rank x) (x y : Fin n) :
    Orbit Q.node x y ↔ ends x=ends y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant Q.node ends hinv k x).symm
  · intro h
    have hx := orbit_root Q ends root rank hinv hz hs x
    have hy := orbit_root Q ends root rank hinv hz hs y
    rw [h] at hx
    exact orbit_trans Q.node hx (orbit_symm (hm_node_inj Q) hy)

#print axioms orbit_iff_ends

end CPGFiniteMapNodes
