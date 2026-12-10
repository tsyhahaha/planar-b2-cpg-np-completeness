import CofacialEdgeRotation
import VertexSplitOrbits

/-! Cofacial insertion preserves planarity. The face-splitting algebra is
exactly the already checked permutation split applied to the old face map.
The auxiliary map below is only an algebraic carrier; it is not asserted to
be a graph embedding or planar. -/

set_option autoImplicit false

namespace CPGCofacialEdgePlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGPermutationCut CPGCofacialEdgeRotation

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

def anchor : Fin (n+2) → Fin n := Fin.addCases id (fun y => G.node (if y=0 then a else b))

noncomputable def nodeLabel (x : Fin (n+2)) : Sum (Fin n) Unit := .inl (cmin G.node (anchor G a b x))

theorem nodeLabel_invariant (x : Fin (n+2)) : nodeLabel G a b ((H).node x)=nodeLabel G a b x := by
  induction x using Fin.addCases with
  | left x =>
    by_cases ha : x=a
    · simp [nodeLabel,anchor,ha,cmin_step (hm_node_inj G)]
    · by_cases hb : x=b
      · simp [nodeLabel,anchor,hb,Ne.symm hne,cmin_step (hm_node_inj G)]
      · simp [nodeLabel,anchor,ha,hb,cmin_step (hm_node_inj G)]
  | right y => simp [nodeLabel,anchor]

theorem node_count : cycleCount G.node ≤ cycleCount (H).node := by
  have h := cycleCount_extend_ge G.node (hm_node_inj G) (H).node old (nodeLabel G a b)
    (nodeLabel_invariant G a b hne) (fun x => by simp [nodeLabel,anchor]) [] (by simp) (by simp)
  simpa only [List.length_nil,Nat.add_zero] using h

noncomputable def faceMap : Hypermap n where
  edge := id
  node := G.face
  face x := Classical.choose (surj (hm_face_inj G) x)
  edgeK x := Classical.choose_spec (surj (hm_face_inj G) x)

theorem face_as_split_node : (H).face =
    (CPGVertexSplitRotation.splitMap (faceMap G) a b (fun _ => rfl) hne).node := rfl

noncomputable def faceLabel (C : Cut G.face a b) : Fin (n+2) → Sum (Fin n) Unit :=
  CPGVertexSplitPlanarity.nodeLabel (faceMap G) a b C

theorem face_count (C : Cut G.face a b) : cycleCount G.face+1 ≤ cycleCount (H).face := by
  rw [face_as_split_node]
  exact CPGVertexSplitPlanarity.node_count (faceMap G) a b (fun _ => rfl) hne C

theorem face_orbit_iff (C : Cut G.face a b) (x y : Fin (n+2)) :
    Orbit (H).face x y ↔ faceLabel G a b C x=faceLabel G a b C y := by
  rw [face_as_split_node]
  exact CPGVertexSplitOrbits.node_orbit_iff (faceMap G) a b (fun _ => rfl) hne C x y

theorem edge_pairing {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e)) (hne : a ≠ b)
    (hp : IsGraphEdge G.edge) : IsGraphEdge (insertMap G a b hne).edge :=
  CPGVertexSplitPlanarity.edge_pairing G a b (graphEdge_involutive hp) hne hp

theorem planar_of_cut {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e)) (hne : a ≠ b)
    (C : Cut G.face a b) (hp : IsGraphEdge G.edge) (hg : G.Planar) :
    (insertMap G a b hne).Planar := by
  have hedges := graphEdge_cycleCount (show 2*e+2=2*(e+1) by omega) (edge_pairing G a b hne hp)
  have hold := graphEdge_cycleCount rfl hp
  have hb := (planar_iff G).mp hg
  unfold Hypermap.eulerRhs at hb
  rw [hold] at hb
  apply planar_of_bounds (insertMap G a b hne) (e+1) (cycleCount G.node)
    (cycleCount G.face+1) G.componentCount
    (by omega) (node_count G a b hne) (face_count G a b hne C) (components_le G a b hne)
  omega

theorem planar_of_same_face {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e)) (hne : a ≠ b)
    (hf : Orbit G.face a b) (hp : IsGraphEdge G.edge) (hg : G.Planar) :
    (insertMap G a b hne).Planar := planar_of_cut G a b hne (ofOrbit hne hf) hp hg

#print axioms nodeLabel_invariant
#print axioms node_count
#print axioms face_as_split_node
#print axioms face_orbit_iff
#print axioms planar_of_same_face

end CPGCofacialEdgePlanarity
