import PlanarMapTransfer

/-! Turn a finite, strictly decreasing rank certificate into map reachability.
This keeps the finite certificates independent of an expensive linked table.
-/

set_option autoImplicit false

namespace CPGFiniteMapReach
open Complexity Complexity.Planar CPGPlanarMapTransfer

theorem of_rank {n : Nat} (Q : Hypermap n) (root : Fin n)
    (rank : Fin n → Nat) (next : Fin n → Fin n)
    (hz : ∀ x, rank x=0 → x=root)
    (hs : ∀ x, 0<rank x → rank (next x)<rank x ∧ Linked.Step Q x (next x))
    (x : Fin n) : Reach Q x root := by
  have aux : ∀ k, ∀ y, rank y=k → Reach Q y root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y hy
      by_cases h0 : rank y=0
      · rw [hz y h0]
        exact reach_refl Q _
      · obtain ⟨hlt,hstep⟩ := hs y (by omega)
        exact reach_trans Q (reach_step Q hstep)
          (ih (rank (next y)) (by omega) (next y) rfl)
  exact aux (rank x) x rfl

#print axioms of_rank

end CPGFiniteMapReach
