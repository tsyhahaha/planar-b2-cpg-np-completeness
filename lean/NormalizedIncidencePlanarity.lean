import NormalizedIncidenceFaceCounts

/-! Occurrence normalization preserves the planarity of the source rotation
system. All new darts reach original darts, old steps are simulated, and the
Euler count bounds use the actual permutations. No connectivity or cycle-size
assumption is made. Exact graph-endpoint realization is separate. -/

set_option autoImplicit false

namespace CPGNormalizedIncidencePlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMapCountCover
open CPGNormalizedIncidenceRotation CPGNormalizedIncidenceNodeCounts CPGNormalizedIncidenceFaceCounts

variable {n : Nat} (P C : Equiv.Perm (Fin n))
local notation "G" => sourceMap P C
local notation "H" => expandedMap P C

private theorem edge_reach (d : Fin (n*6)) : Reach H d ((H).edge d) :=
  reach_step H (Or.inl rfl)
private theorem node_reach (d : Fin (n*6)) : Reach H d ((H).node d) :=
  reach_step H (Or.inr (Or.inl rfl))
private theorem face_reach (d : Fin (n*6)) : Reach H d ((H).face d) :=
  reach_step H (Or.inr (Or.inr rfl))

theorem source_variable_reach (o : Fin n) : Reach H (dart o 0) (dart (P.symm o) 0) := by
  have h1 : Reach H (dart o 0) (dart (P.symm o) 5) := by
    simpa [expandedMap,expandedNode,lift,dart] using node_reach P C (dart o 0)
  have h2 : Reach H (dart (P.symm o) 5) (dart (P.symm o) 3) := by
    simpa [expandedMap,expandedFace,lift,dart] using face_reach P C (dart (P.symm o) 5)
  have h3 : Reach H (dart (P.symm o) 3) (dart (P.symm o) 2) := by
    simpa [expandedMap,expandedEdge,lift,dart] using edge_reach P C (dart (P.symm o) 3)
  have h4 : Reach H (dart (P.symm o) 2) (dart (P.symm o) 0) := by
    simpa [expandedMap,expandedNode,lift,dart] using node_reach P C (dart (P.symm o) 2)
  exact reach_trans H h1 (reach_trans H h2 (reach_trans H h3 h4))

theorem source_face_reach (o : Fin n) : Reach H (dart o 1) (dart (P o) 0) := by
  have h1 : Reach H (dart o 1) (dart o 2) := by
    simpa [expandedMap,expandedFace,lift,dart] using face_reach P C (dart o 1)
  have h2 : Reach H (dart o 2) (dart o 4) := by
    simpa [expandedMap,expandedFace,lift,dart] using face_reach P C (dart o 2)
  have h3 : Reach H (dart o 4) (dart (P o) 0) := by
    simpa [expandedMap,expandedFace,lift,dart] using face_reach P C (dart o 4)
  exact reach_trans H h1 (reach_trans H h2 h3)

theorem old_steps (x y : Fin (n*2)) (hs : Linked.Step G x y) : Reach H (old x) (old y) := by
  rcases hs with h|h|h <;> subst y <;>
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective x <;> fin_cases s
  · simpa [sourceMap,sourceEdge,old,expandedMap,expandedEdge,lift,dart] using edge_reach P C (dart o 0)
  · simpa [sourceMap,sourceEdge,old,expandedMap,expandedEdge,lift,dart] using edge_reach P C (dart o 1)
  · simpa [sourceMap,sourceNode,old,lift,dart] using source_variable_reach P C o
  · simpa [sourceMap,sourceNode,old,expandedMap,expandedNode,lift,dart] using node_reach P C (dart o 1)
  · simpa [sourceMap,sourceFace,old,expandedMap,expandedFace,lift,dart] using face_reach P C (dart o 0)
  · simpa [sourceMap,sourceFace,old,lift,dart] using source_face_reach P C o

def project (d : Fin (n*6)) : Fin (n*2) :=
  let r := finProdFinEquiv.symm d
  ![dart r.1 0,dart r.1 1,dart r.1 0,dart r.1 0,dart (P r.1) 0,dart (P r.1) 0] r.2

theorem reaches_old (d : Fin (n*6)) : Reach H d (old (project P d)) := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  fin_cases s
  · simpa [project,old,dart] using reach_refl H (dart o 0)
  · simpa [project,old,dart] using reach_refl H (dart o 1)
  · simpa [project,old,dart,expandedMap,expandedNode,lift] using node_reach P C (dart o 2)
  · have h1 : Reach H (dart o 3) (dart o 2) := by
      simpa [expandedMap,expandedEdge,lift,dart] using edge_reach P C (dart o 3)
    have h2 : Reach H (dart o 2) (dart o 0) := by
      simpa [expandedMap,expandedNode,lift,dart] using node_reach P C (dart o 2)
    simpa [project,old,dart] using reach_trans H h1 h2
  · simpa [project,old,dart,expandedMap,expandedFace,lift] using face_reach P C (dart o 4)
  · have h1 : Reach H (dart o 5) (dart o 4) := by
      simpa [expandedMap,expandedEdge,lift,dart] using edge_reach P C (dart o 5)
    have h2 : Reach H (dart o 4) (dart (P o) 0) := by
      simpa [expandedMap,expandedFace,lift,dart] using face_reach P C (dart o 4)
    simpa [project,old,dart] using reach_trans H h1 h2

theorem components_le : (H).componentCount ≤ (G).componentCount :=
  components_le_of_cover G H old (project P) (old_steps P C) (reaches_old P C)

theorem planar (hg : (G).Planar) : (H).Planar := by
  have hge : cycleCount (G).edge=n :=
    graphEdge_cycleCount (by omega) (source_edge_pairing P C)
  have hhe : cycleCount (H).edge=3*n :=
    graphEdge_cycleCount (by omega) (expanded_edge_pairing P C)
  have hgn := source_nodes_le P C
  have hhn := expanded_nodes_ge P C
  have hhf := expanded_faces_ge P C
  have hhc := components_le P C
  rw [planar_iff] at hg ⊢
  unfold Hypermap.eulerRhs at hg ⊢
  omega

#print axioms old_steps
#print axioms components_le
#print axioms planar

end CPGNormalizedIncidencePlanarity
