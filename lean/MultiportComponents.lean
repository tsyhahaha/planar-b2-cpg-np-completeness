import MultiportSplice

/-! Replacing a complete source node by a connected leaf-port patch creates
no new connected component. All patch steps and old map steps are simulated.
-/

set_option autoImplicit false

namespace CPGMultiportComponents
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMultiportBoundary CPGMultiportSplice

variable {n m r : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
local notation "H" => splice G Q A B he hq
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

theorem patch_steps (x y : Fin m) (hs : Linked.Step Q x y) : Reach H (fresh x) (fresh y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (edge_fresh G Q A B he hq x))
  · cases hx : B.index x with
    | none => exact reach_step H (Or.inr (Or.inl (by simp [hx])))
    | some i =>
      have hi := B.toPorts.dart_of_index hx
      rw [←hi,B.leaf]
      exact reach_refl H _
  · cases hx : B.index (Q.edge x) with
    | none => exact reach_step H (Or.inr (Or.inr (by simp [hx])))
    | some i =>
      have hi := B.toPorts.dart_of_index hx
      have hf : Q.face x=B.dart i := by
        apply hm_node_inj Q
        rw [B.leaf,hi]
        have h := Q.edgeK (Q.edge x)
        simpa only [hq x] using h
      have h1 : (H).face (fresh x)=old (A.dart i) := by simp [hx]
      have h2 : (H).node (old (A.dart i))=fresh (Q.face x) := by
        simp [A.toPorts.index_dart,hf]
      exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
        (reach_step H (Or.inr (Or.inl h2)))

variable (connected : ∀ y, Reach Q y (B.dart A.root))
include connected

theorem patch_reach (x y : Fin m) : Reach H (fresh x) (fresh y) :=
  reach_simulation Q H fresh (patch_steps G Q A B he hq)
    (reach_trans Q (connected x) (reach_symm Q (connected y)))

theorem old_node_step (x : Fin n) : Reach H (old x) (old (G.node x)) := by
  cases hx : A.index x with
  | none => exact reach_step H (Or.inr (Or.inl (by simp [hx])))
  | some i =>
    have hi := A.toPorts.dart_of_index hx
    have h1 : (H).node (old x)=fresh (B.dart i) := by simp [hx]
    have h2 := patch_reach G Q A B he hq connected (B.dart i) (B.dart (A.order i))
    have h3 : (H).node (fresh (B.dart (A.order i)))=old (G.node x) := by
      simp only [node_fresh,B.toPorts.index_dart]
      rw [←A.node_dart i,hi]
    exact reach_trans H (reach_step H (Or.inr (Or.inl h1)))
      (reach_trans H h2 (reach_step H (Or.inr (Or.inl h3))))

theorem old_steps (x y : Fin n) (hs : Linked.Step G x y) : Reach H (old x) (old y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (edge_old G Q A B he hq x))
  · exact old_node_step G Q A B he hq connected x
  · have h1 := reach_step H (Or.inl (edge_old G Q A B he hq x))
    have h2 := reach_symm H (old_node_step G Q A B he hq connected (G.face x))
    have hn : G.node (G.face x)=G.edge x := by
      simpa only [he x] using G.edgeK (G.edge x)
    rw [hn] at h2
    exact reach_trans H h1 h2

theorem components_le : (H).componentCount ≤ G.componentCount := by
  apply componentCount_prefix_le G H (old_steps G Q A B he hq connected)
  intro x hx
  induction x using Fin.addCases with
  | left x => have := x.isLt; simp at hx; omega
  | right y =>
    refine ⟨A.dart A.root,?_⟩
    have h1 := patch_reach G Q A B he hq connected y (B.dart A.root)
    have h2 : (H).node (fresh (B.dart A.root))=old (A.dart A.root) := by simp [B.toPorts.index_dart]
    exact reach_trans H h1 (reach_step H (Or.inr (Or.inl h2)))

#print axioms patch_steps
#print axioms old_steps
#print axioms components_le

end CPGMultiportComponents
