import MultiportComponents
import MultiportNodeCounts
import MultiportFaces

/-! Euler proof for replacing a node by a connected planar port patch. The
face-routing contract is explicit; merely planar pieces are not sufficient.
-/

set_option autoImplicit false

namespace CPGMultiportPlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMultiportBoundary CPGMultiportSplice
open CPGMultiportFaces

theorem edge_pairing {e q r : Nat} (G : Hypermap (2*e)) (Q : Hypermap (2*q))
    (A : NodePorts G r) (B : LeafPorts Q r)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge) :
    IsGraphEdge (splice G Q A B he hq).edge := by
  intro x
  induction x using Fin.addCases with
  | left x => simpa only [edge_old,Fin.val_castAdd] using hG x
  | right y =>
    simp only [edge_fresh,Fin.val_natAdd]
    have hmod : (2*e+y.val)%2=y.val%2 := by omega
    rw [hmod,hQ y]
    rcases Nat.mod_two_eq_zero_or_one y.val with h0|h1
    · simp [h0,Nat.add_assoc]
    · simp only [h1,show Nat.beq 1 0=false from rfl,cond_false]
      omega

theorem planar {e q r f : Nat} (G : Hypermap (2*e)) (Q : Hypermap (2*q))
    (A : NodePorts G r) (B : LeafPorts Q r)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge)
    (connected : ∀ y, Reach Q y (B.dart A.root))
    (R : FaceRoute Q B A.order f) (budget : q+1 ≤ cycleCount Q.node+f)
    (hg : G.Planar) : (splice G Q A B he hq).Planar := by
  let H := splice G Q A B he hq
  have hge := graphEdge_cycleCount rfl hG
  have hhe := graphEdge_cycleCount (show 2*e+2*q=2*(e+q) by omega)
    (edge_pairing G Q A B he hq hG hQ)
  have hn := CPGMultiportNodeCounts.nodes_le G Q A B he hq
  have hf := faces_ge G Q A B he hq R
  have hc := CPGMultiportComponents.components_le G Q A B he hq connected
  rw [planar_iff] at hg ⊢
  unfold Hypermap.eulerRhs at hg ⊢
  omega

#print axioms edge_pairing
#print axioms planar

end CPGMultiportPlanarity
