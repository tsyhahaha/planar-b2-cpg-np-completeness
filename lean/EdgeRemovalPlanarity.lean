import EdgeRemovalCycleCounts

/-! Deleting the explicit inserted edge preserves planarity when its corner
vertices remain connected without that edge. This hypothesis is a path in the
smaller graph, not an assumed component-count equality or a planar conclusion.
-/

set_option autoImplicit false

namespace CPGEdgeRemovalPlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMapCountReflection
open CPGCofacialEdgeRotation CPGEdgeRemovalCycleCounts

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

def projection : Fin (n+2) → Fin n := Fin.addCases id (fun y => if y=0 then a else b)

theorem project_steps (hc : Reach G a b) (x y : Fin (n+2)) (hs : Linked.Step H x y) :
    Reach G (projection a b x) (projection a b y) := by
  rcases hs with h|h|h <;> subst y
  · induction x using Fin.addCases with
    | left x => simpa [projection] using reach_step G (Or.inl (rfl : G.edge x=G.edge x))
    | right y =>
      fin_cases y
      · simpa [projection] using hc
      · simpa [projection] using reach_symm G hc
  · induction x using Fin.addCases with
    | left x =>
      by_cases ha : x=a
      · simpa [projection,ha] using reach_refl G a
      · by_cases hb : x=b
        · simpa [projection,hb,Ne.symm hne] using reach_refl G b
        · simpa [projection,ha,hb] using reach_step G (Or.inr (Or.inl (rfl : G.node x=G.node x)))
    | right y =>
      simpa [projection] using reach_step G
        (Or.inr (Or.inl (rfl : G.node (if y=0 then a else b)=G.node (if y=0 then a else b))))
  · induction x using Fin.addCases with
    | left x =>
      have hf := reach_step G (Or.inr (Or.inr (rfl : G.face x=G.face x)))
      by_cases ha : G.face x=a
      · simpa [projection,ha] using hf
      · by_cases hb : G.face x=b
        · simpa [projection,hb,Ne.symm hne] using hf
        · simpa [projection,ha,hb] using hf
    | right y =>
      fin_cases y
      · simpa [projection] using hc
      · simpa [projection] using reach_symm G hc

theorem components_le (hc : Reach G a b) : G.componentCount ≤ (H).componentCount := by
  apply components_prefix_reflect_le G H
  intro x y h
  have hs := reach_simulation H G (projection a b) (project_steps G a b hne hc) h
  simpa only [projection,Fin.addCases_left,id_eq] using hs

theorem planar_of_inserted_planar {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (hne : a ≠ b) (hp : IsGraphEdge G.edge) (hc : Reach G a b)
    (hg : (insertMap G a b hne).Planar) : G.Planar := by
  have he := graphEdge_cycleCount rfl hp
  have he' := graphEdge_cycleCount (show 2*e+2=2*(e+1) by omega)
    (CPGCofacialEdgePlanarity.edge_pairing G a b hne hp)
  have hn := node_count_le G a b hne
  have hf := face_count_le G a b hne
  have hc' := components_le G a b hne hc
  have hb := (planar_iff _).mp hg
  apply (planar_iff G).mpr
  unfold Hypermap.eulerRhs at hb ⊢
  rw [he'] at hb
  rw [he]
  omega

#print axioms project_steps
#print axioms components_le
#print axioms planar_of_inserted_planar

end CPGEdgeRemovalPlanarity
