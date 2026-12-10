import PlanarNodeOrbits

/-! Count bounds for removing darts. Orbit reflection distinguishes cycles;
one exceptional source cycle may be discarded. Component reflection is stated
on an actual prefix inclusion and does not assume connectivity is preserved.
-/

set_option autoImplicit false

namespace CPGMapCountReflection
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits

theorem cycles_le_of_reflect {n m : Nat} (p : Fin n → Fin n) (q : Fin m → Fin m)
    (hp : Function.Injective p) (hq : Function.Injective q) (i : Fin n → Fin m)
    (hr : ∀ x y, Orbit q (i x) (i y) → Orbit p x y) : cycleCount p ≤ cycleCount q := by
  let roots := (List.finRange n).filter (CycleMin p)
  have hnd : roots.Nodup := (List.nodup_finRange n).filter _
  have he (x : Fin n) (hx : x ∈ roots) : cmin p x=x :=
    (cmin_eq_iff hp x).mpr (List.mem_filter.mp hx).2
  have hd : ((roots.map i).map (cmin q)).Nodup := by
    rw [List.map_map]
    apply nodup_map_of_injOn' _ hnd
    intro x hx y hy h
    have ho := hr x y ((orbit_iff_cmin hq _ _).mpr h)
    have hc := (orbit_iff_cmin hp x y).mp ho
    simpa only [he x hx,he y hy] using hc
  have hb := cycleCount_ge q (cmin q) (cmin_step hq) (roots.map i) hd
  simpa only [roots,List.length_map,←List.countP_eq_length_filter,cycleCount_eq] using hb

theorem cycles_le_add_one {n m : Nat} (p : Fin n → Fin n) (hp : Function.Injective p)
    (q : Fin m → Fin m) (i : Fin n → Fin m) (label : Fin m → Fin n) (bad : Fin n)
    (hinv : ∀ x, label (q x)=label x)
    (hlabel : ∀ x, cmin p x ≠ bad → label (i x)=cmin p x) :
    cycleCount p ≤ cycleCount q+1 := by
  let roots := (List.finRange n).filter (CycleMin p)
  have hnd : roots.Nodup := (List.nodup_finRange n).filter _
  have he (x : Fin n) (hx : x ∈ roots.erase bad) : label (i x)=x := by
    obtain ⟨hb,hx⟩ := hnd.mem_erase_iff.mp hx
    have hc := (cmin_eq_iff hp x).mpr (List.mem_filter.mp hx).2
    rw [hlabel x (by simpa only [hc] using hb),hc]
  have hd : (((roots.erase bad).map i).map label).Nodup := by
    rw [List.map_map]
    have hh : (roots.erase bad).map (label ∘ i) = roots.erase bad := by
      calc
        (roots.erase bad).map (label ∘ i) = (roots.erase bad).map id :=
          List.map_inj_left.mpr he
        _ = roots.erase bad := List.map_id _
    rw [hh]
    exact hnd.erase bad
  have hb := cycleCount_ge q label hinv ((roots.erase bad).map i) hd
  have hl : roots.length-1 ≤ (roots.erase bad).length := List.le_length_erase
  have hc : roots.length=cycleCount p := by simp only [roots,←List.countP_eq_length_filter,cycleCount_eq]
  simp only [List.length_map] at hb
  omega

theorem components_prefix_reflect_le {n k : Nat} (G : Hypermap n) (H : Hypermap (n+k))
    (hr : ∀ x y, Reach H (Fin.castAdd k x) (Fin.castAdd k y) → Reach G x y) :
    G.componentCount ≤ H.componentCount := by
  let root : Fin n → Bool := fun x => ComponentRoot H (Fin.castAdd k x)
  have hc : G.componentCount ≤ (List.finRange n).countP root := by
    apply componentCount_le G root
    intro x hx
    obtain ⟨y,hy,hreach⟩ := not_component_root H hx
    have hy' : y.val < n := by have := x.isLt; simp only [Fin.val_castAdd] at hy; omega
    let z : Fin n := ⟨y.val,hy'⟩
    have hz : Fin.castAdd k z=y := Fin.ext rfl
    rw [←hz] at hreach
    exact ⟨z,hy,hr x z hreach⟩
  let roots := (List.finRange n).filter root
  have hi : Function.Injective (Fin.castAdd k : Fin n → Fin (n+k)) := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Fin (n+k) => z.val) h)
  have hnd : (roots.map (Fin.castAdd k)).Nodup :=
    ((List.nodup_finRange n).filter root).map hi
  have hs : roots.map (Fin.castAdd k) ⊆ (List.finRange (n+k)).filter (ComponentRoot H) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩
  have hb := List.Nodup.length_le_of_subset hnd hs
  simp only [List.length_map,roots,←List.countP_eq_length_filter] at hb
  exact hc.trans hb

#print axioms cycles_le_of_reflect
#print axioms cycles_le_add_one
#print axioms components_prefix_reflect_le

end CPGMapCountReflection
