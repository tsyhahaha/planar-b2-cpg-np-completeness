import EdgeInsertionBridgeFaces
import EdgeInsertionComponents
import EdgeRemovalPlanarity

/-! Erasure also preserves planarity when the removed edge was a bridge.
Both corner vertices have surviving darts in this insertion/erasure model. -/

set_option autoImplicit false

namespace CPGEdgeErasurePlanarity
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGCofacialEdgeRotation CPGEdgeRemovalCycleCounts CPGEdgeInsertionBridgeFaces
open CPGEdgeInsertionComponents

theorem orbit_reach {n : Nat} (G : Hypermap n) (p : Fin n → Fin n)
    (hs : ∀ x, Linked.Step G x (p x)) {x y : Fin n} (h : Orbit p x y) : Reach G x y := by
  obtain ⟨k,rfl⟩ := h
  induction k generalizing x with
  | zero => exact reach_refl G x
  | succ k ih => exact reach_trans G (reach_step G (hs x)) (ih (x := p x))

theorem planar_of_inserted_bridge {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (hne : a ≠ b) (hp : IsGraphEdge G.edge) (hc : ¬Reach G a b)
    (hg : (insertMap G a b hne).Planar) : G.Planar := by
  have hsep : ¬Orbit G.face a b := fun h => hc
    (orbit_reach G G.face (fun _ => Or.inr (Or.inr rfl)) h)
  have he := graphEdge_cycleCount rfl hp
  have he' := graphEdge_cycleCount (show 2*e+2=2*(e+1) by omega)
    (CPGCofacialEdgePlanarity.edge_pairing G a b hne hp)
  have hn := node_count_le G a b hne
  have hf := face_count_drop G a b hne hsep
  have hc' := components_drop_le_one G a b hne
  have hb := (planar_iff _).mp hg
  apply (planar_iff G).mpr
  unfold Hypermap.eulerRhs at hb ⊢
  rw [he'] at hb
  rw [he]
  omega

theorem planar_of_inserted_planar {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (hne : a ≠ b) (hp : IsGraphEdge G.edge)
    (hg : (insertMap G a b hne).Planar) : G.Planar := by
  by_cases hc : Reach G a b
  · exact CPGEdgeRemovalPlanarity.planar_of_inserted_planar G a b hne hp hc hg
  · exact planar_of_inserted_bridge G a b hne hp hc hg

#print axioms orbit_reach
#print axioms planar_of_inserted_bridge
#print axioms planar_of_inserted_planar

end CPGEdgeErasurePlanarity
