import ComponentRoots

/-! Count upper bounds from explicitly covering permutation orbits or map
components. These do not require a prefix inclusion or a chosen dart order. -/

set_option autoImplicit false

namespace CPGMapCountCover
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer CPGComponentRoots

theorem cycles_le_cover {n : Nat} (p : Fin n → Fin n) (hp : Function.Injective p)
    (xs : List (Fin n)) (hc : ∀ x, ∃ y ∈ xs, Orbit p x y) : cycleCount p ≤ xs.length := by
  classical
  choose r hr ho using hc
  let roots := (List.finRange n).filter (CycleMin p)
  have he (x : Fin n) (hx : x ∈ roots) : cmin p x=x :=
    (cmin_eq_iff hp x).mpr (List.mem_filter.mp hx).2
  have hd : (roots.map r).Nodup := by
    apply nodup_map_of_injOn' _ ((List.nodup_finRange n).filter _)
    intro x hx y hy h
    have hxy : cmin p x=cmin p y :=
      ((orbit_iff_cmin hp _ _).mp (ho x)).trans
        ((congrArg (cmin p) h).trans ((orbit_iff_cmin hp _ _).mp (ho y)).symm)
    simpa only [he x hx,he y hy] using hxy
  have hs : roots.map r ⊆ xs := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact hr x
  have hb := List.Nodup.length_le_of_subset hd hs
  simpa only [List.length_map,roots,←List.countP_eq_length_filter,cycleCount_eq] using hb

theorem components_le_of_cover {n m : Nat} (G : Hypermap n) (H : Hypermap m)
    (i : Fin n → Fin m) (p : Fin m → Fin n)
    (hs : ∀ x y, Linked.Step G x y → Reach H (i x) (i y))
    (hc : ∀ x, Reach H x (i (p x))) : H.componentCount ≤ G.componentCount := by
  let roots := (List.finRange m).filter (ComponentRoot H)
  let label : Fin n → Fin m := fun x => root H (i x)
  have he (x : Fin m) (hx : x ∈ roots) : label (p x)=x := by
    have hh := (root_eq_iff H x).mpr (List.mem_filter.mp hx).2
    exact (root_invariant H (hc x)).symm.trans hh
  have hd : ((roots.map p).map label).Nodup := by
    rw [List.map_map]
    have hh : roots.map (label ∘ p)=roots := by
      calc
        _ = roots.map id := List.map_inj_left.mpr he
        _ = _ := List.map_id _
    rw [hh]
    exact (List.nodup_finRange m).filter _
  have hi : ∀ x y, Reach G x y → label x=label y := by
    intro x y h
    exact root_invariant H (reach_simulation G H i hs h)
  have hb := componentCount_ge G label hi (roots.map p) hd
  change (List.finRange m).countP (ComponentRoot H) ≤ G.componentCount
  simpa only [List.length_map,roots,←List.countP_eq_length_filter] using hb

#print axioms cycles_le_cover
#print axioms components_le_of_cover

end CPGMapCountCover
