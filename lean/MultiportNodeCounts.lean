import MultiportSplice

/-! Node-count lower bound for complete-node replacement. Exactly the selected
old node may be lost; every patch node and every other old node is retained.
-/

set_option autoImplicit false

namespace CPGMultiportNodeCounts
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGMultiportBoundary CPGMultiportSplice

variable {n m r : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
local notation "H" => splice G Q A B he hq
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

noncomputable def nodeLabel : Fin (n+m) → Fin m ⊕ Fin n :=
  Fin.addCases (fun x => match A.index x with
    | none => .inr (cmin G.node x)
    | some i => .inl (cmin Q.node (B.dart i)))
  (fun y => .inl (cmin Q.node y))

theorem label_step (x : Fin (n+m)) : nodeLabel G Q A B ((H).node x)=nodeLabel G Q A B x := by
  induction x using Fin.addCases with
  | left x =>
    cases hx : A.index x with
    | none => simp [nodeLabel,hx,A.rotate,cmin_step (hm_node_inj G)]
    | some i => simp [nodeLabel,hx]
  | right y =>
    cases hy : B.index y with
    | none => simp [nodeLabel,hy,cmin_step (hm_node_inj Q)]
    | some i =>
      have hi := B.toPorts.dart_of_index hy
      simp [nodeLabel,hy,A.toPorts.index_dart,hi]

theorem outside_of_root_ne (x : Fin n) (hx : cmin G.node x ≠ cmin G.node (A.dart A.root)) :
    A.index x=none := by
  cases hi : A.index x with
  | none => rfl
  | some i =>
    have heq := (orbit_iff_cmin (hm_node_inj G) _ _).mp (A.same i)
    rw [A.toPorts.dart_of_index hi] at heq
    exact False.elim (hx heq.symm)

theorem nodes_le : cycleCount G.node+cycleCount Q.node ≤ cycleCount (H).node+1 := by
  let roots := (List.finRange n).filter (CycleMin G.node)
  let bad := cmin G.node (A.dart A.root)
  let kept := roots.erase bad
  let extra := kept.map old
  have hnd : roots.Nodup := (List.nodup_finRange n).filter _
  have hlabel (x : Fin n) (hx : x ∈ kept) : nodeLabel G Q A B (old x)=Sum.inr x := by
    obtain ⟨hb,hr⟩ := hnd.mem_erase_iff.mp hx
    have hc := (cmin_eq_iff (hm_node_inj G) x).mpr (List.mem_filter.mp hr).2
    have ho := outside_of_root_ne G A x (by simpa only [hc] using hb)
    simp [nodeLabel,ho,hc]
  have hl : extra.map (nodeLabel G Q A B)=kept.map Sum.inr := by
    rw [List.map_map]
    exact List.map_inj_left.mpr hlabel
  have hd : (extra.map (nodeLabel G Q A B)).Nodup := by
    rw [hl]
    exact (hnd.erase bad).map Sum.inr_injective
  have hn : ∀ x ∈ extra, ∃ y, nodeLabel G Q A B x=Sum.inr y := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hlabel y hy⟩
  have hb := cycleCount_extend_ge Q.node (hm_node_inj Q) (H).node fresh (nodeLabel G Q A B)
    (label_step G Q A B he hq) (by intro y; simp [nodeLabel]) extra hd hn
  have hk : roots.length-1 ≤ kept.length := List.le_length_erase
  have hr : roots.length=cycleCount G.node := by
    simp only [roots,←List.countP_eq_length_filter,cycleCount_eq]
  simp only [extra,List.length_map] at hb
  omega

#print axioms label_step
#print axioms nodes_le

end CPGMultiportNodeCounts
