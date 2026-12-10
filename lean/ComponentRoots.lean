import MapCountReflection

/-! Canonical least darts of connected components and counting by invariant
labels. These bounds are for actual hypermap reachability, not assumed counts. -/

set_option autoImplicit false

namespace CPGComponentRoots
open Complexity Complexity.Planar CPGPlanarMapTransfer

variable {n : Nat} (G : Hypermap n)

theorem reach_class_eq {x y : Fin n} (h : Reach G x y) : Reach G x=Reach G y := by
  funext z
  apply propext
  exact ⟨fun hx => reach_trans G (reach_symm G h) hx,fun hy => reach_trans G h hy⟩

noncomputable def root (x : Fin n) : Fin n :=
  Classical.choose (exists_least_label (Reach G) x)

theorem root_class (x : Fin n) : Reach G (root G x)=Reach G x :=
  (Classical.choose_spec (exists_least_label (Reach G) x)).1

theorem root_reach (x : Fin n) : Reach G x (root G x) := by
  rw [←root_class G x]
  exact reach_refl G _

theorem root_le {x y : Fin n} (h : Reach G x y) : (root G x).val ≤ y.val :=
  (Classical.choose_spec (exists_least_label (Reach G) x)).2 y (reach_class_eq G h).symm

theorem root_invariant {x y : Fin n} (h : Reach G x y) : root G x=root G y := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact root_le G (reach_trans G h (root_reach G y))
  · exact root_le G (reach_trans G (reach_symm G h) (root_reach G x))

theorem reach_iff_root (x y : Fin n) : Reach G x y ↔ root G x=root G y := by
  refine ⟨root_invariant G,fun h => ?_⟩
  exact reach_trans G (root_reach G x) (h ▸ reach_symm G (root_reach G y))

theorem root_eq_iff (x : Fin n) : root G x=x ↔ ComponentRoot G x=true := by
  constructor
  · intro hx
    apply List.all_eq_true.mpr
    intro y _
    by_cases hr : G.linked n x y=true
    · have hl := root_le G (show Reach G x y from ⟨n,hr⟩)
      rw [hx] at hl
      simp [hr,Nat.ble_eq.mpr hl]
    · simp [hr]
  · intro hx
    obtain ⟨k,hk⟩ := root_reach G x
    have hs := Linked.linked_stable G hk
    have hl := List.all_eq_true.mp hx (root G x) (List.mem_finRange _)
    simp only [hs,Bool.not_true,Bool.false_or,Nat.ble_eq] at hl
    exact Fin.ext (Nat.le_antisymm (root_le G (reach_refl G x)) hl)

theorem componentCount_ge {β : Type} (label : Fin n → β)
    (hi : ∀ x y, Reach G x y → label x=label y)
    (xs : List (Fin n)) (hd : (xs.map label).Nodup) : xs.length ≤ G.componentCount := by
  have hr (x : Fin n) : ComponentRoot G (root G x)=true :=
    (root_eq_iff G _).mp ((root_invariant G (root_reach G x)).symm)
  have he : (xs.map (root G)).map label=xs.map label := by
    rw [List.map_map]
    exact List.map_inj_left.mpr (fun x _ => (hi x _ (root_reach G x)).symm)
  have hd' : (xs.map (root G)).Nodup := nodup_of_map label (he ▸ hd)
  have hb := length_le_countP (ComponentRoot G) (xs.map (root G)) hd' (by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact hr x)
  change (xs.map (root G)).length ≤ G.componentCount at hb
  simpa only [List.length_map] using hb

theorem label_reach {β : Type} (label : Fin n → β)
    (hs : ∀ x y, Linked.Step G x y → label x=label y)
    {x y : Fin n} (h : Reach G x y) : label x=label y := by
  obtain ⟨k,hk⟩ := h
  induction k generalizing y with
  | zero => exact congrArg label ((Linked.linked_zero G x y).mp hk)
  | succ k ih =>
    rcases (Linked.linked_succ G k x y).mp hk with h|⟨z,hz,hstep⟩
    · exact ih h
    · exact (ih hz).trans (hs z y hstep)

theorem components_le_add_one {m : Nat} (H : Hypermap m) (i : Fin n → Fin m)
    (label : Fin m → Fin n) (bad : Fin n)
    (hi : ∀ x y, Reach H x y → label x=label y)
    (hl : ∀ x, root G x ≠ bad → label (i x)=root G x) :
    G.componentCount ≤ H.componentCount+1 := by
  let roots := (List.finRange n).filter (ComponentRoot G)
  have hd : roots.Nodup := (List.nodup_finRange n).filter _
  have he (x : Fin n) (hx : x ∈ roots.erase bad) : label (i x)=x := by
    obtain ⟨hb,hx⟩ := hd.mem_erase_iff.mp hx
    have hr := (root_eq_iff G x).mpr (List.mem_filter.mp hx).2
    rw [hl x (by simpa only [hr] using hb),hr]
  have hnd : (((roots.erase bad).map i).map label).Nodup := by
    rw [List.map_map]
    have hh : (roots.erase bad).map (label ∘ i)=roots.erase bad := by
      calc
        _ = (roots.erase bad).map id := List.map_inj_left.mpr he
        _ = _ := List.map_id _
    rw [hh]
    exact hd.erase bad
  have hb := componentCount_ge H label hi ((roots.erase bad).map i) hnd
  have hc : roots.length=G.componentCount := by
    simp only [roots,←List.countP_eq_length_filter]
    rfl
  have he' : roots.length-1 ≤ (roots.erase bad).length := List.le_length_erase
  simp only [List.length_map] at hb
  omega

#print axioms reach_iff_root
#print axioms componentCount_ge
#print axioms components_le_add_one

end CPGComponentRoots
