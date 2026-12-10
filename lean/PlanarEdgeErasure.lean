import EdgeErasureBoundary
import EdgeRemovalPlanarity

/-! Edge deletion for an actual edge list and embedding. The result is the
unchanged prefix edge list. The last edge's two node successors must be old
darts, and its corners must still be connected in the constructed erased map.
Bridge deletion and isolated endpoints are not asserted here.
-/

set_option autoImplicit false

namespace CPGPlanarEdgeErasure
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGEdgeErasureRotation CPGEdgeErasureBoundary

theorem old_node_orbit_iff {n : Nat} (H : Hypermap (n+2)) (D : Boundary H) (x y : Fin n) :
    Orbit (eraseMap H D).node x y ↔ Orbit H.node (Fin.castAdd 2 x) (Fin.castAdd 2 y) := by
  have h := CPGCofacialEdgeOrbits.node_orbit_iff (eraseMap H D) D.a D.b (corners_ne H D)
    (Fin.castAdd 2 x) (Fin.castAdd 2 y)
  have he := congrArg Hypermap.node (reinsert_eq H D)
  rw [he] at h
  simp only [CPGCofacialEdgePlanarity.nodeLabel,CPGCofacialEdgePlanarity.anchor,
    Fin.addCases_left,id_eq,Sum.inl.injEq] at h
  exact (orbit_iff_cmin (hm_node_inj (eraseMap H D)) x y).trans h.symm

theorem erased_planar {e : Nat} (H : Hypermap (2*e+2)) (D : Boundary H)
    (hp : IsGraphEdge (eraseMap H D).edge)
    (hc : Reach (eraseMap H D) D.a D.b) (hg : H.Planar) : (eraseMap H D).Planar := by
  apply CPGEdgeRemovalPlanarity.planar_of_inserted_planar
    (eraseMap H D) D.a D.b (corners_ne H D) hp hc
  rw [reinsert_eq H D]
  exact hg

theorem halfEdgeEnd_prefix {V : Type} (es : List (V × V)) (p q : V) (d : Fin (2*es.length)) :
    halfEdgeEnd (es ++ [(p,q)]) d.val = halfEdgeEnd es d.val := by
  have hi : d.val/2 < es.length := by have := d.isLt; omega
  simp only [halfEdgeEnd,List.getElem?_append_left hi]

theorem planar_prefix {V : Type} (es : List (V × V)) (p q : V)
    (H : Hypermap (2*es.length+2)) (hp : IsGraphEdge H.edge)
    (hn : ∀ x y, (∃ k, iterate H.node k x=y) ↔
      halfEdgeEnd (es ++ [(p,q)]) x.val=halfEdgeEnd (es ++ [(p,q)]) y.val)
    (hg : H.Planar) (u v : Fin (2*es.length))
    (h0 : H.node (Fin.natAdd (2*es.length) 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd (2*es.length) 1)=Fin.castAdd 2 v)
    (hc : Reach (eraseMap H (graphBoundary H hp u v h0 h1))
      (graphBoundary H hp u v h0 h1).a (graphBoundary H hp u v h0 h1).b) :
    PlanarGraph es := by
  let D := graphBoundary H hp u v h0 h1
  refine ⟨eraseMap H D,erased_graph H hp u v h0 h1,?_,
    erased_planar H D (erased_graph H hp u v h0 h1) hc hg⟩
  intro x y
  have h := hn (Fin.castAdd 2 x) (Fin.castAdd 2 y)
  simp only [Fin.val_castAdd,halfEdgeEnd_prefix] at h
  exact (old_node_orbit_iff H D x y).trans h

#print axioms old_node_orbit_iff
#print axioms erased_planar
#print axioms planar_prefix

end CPGPlanarEdgeErasure
