import VertexSplitGraph

/-! Vertex splitting for an actual input edge list and one of its planar
embeddings. The old vertex type is retained as the left summand; only one fresh
vertex and one joining edge are added. No graph endpoints are silently merged.
-/

set_option autoImplicit false

namespace CPGPlanarVertexSplit
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGPermutationCut CPGVertexSplitGraph

variable {V : Type}

def endOf (es : List (V × V)) (d : Fin (2*es.length)) : V :=
  let i : Fin es.length := ⟨d.val/2,by have := d.isLt; omega⟩
  cond (Nat.beq (d.val%2) 0) es[i].1 es[i].2

theorem halfEdgeEnd_endOf (es : List (V × V)) (d : Fin (2*es.length)) :
    halfEdgeEnd es d.val = some (endOf es d) := by
  have hi : d.val/2 < es.length := by have := d.isLt; omega
  rw [halfEdgeEnd,List.getElem?_eq_getElem hi]
  rfl

theorem ends_same (es : List (V × V)) (G : Hypermap (2*es.length))
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (x y : Fin (2*es.length)) : Orbit G.node x y ↔ endOf es x = endOf es y := by
  simpa only [Orbit,halfEdgeEnd_endOf,Option.some.injEq] using hn x y

theorem arc_same_vertex (es : List (V × V)) (G : Hypermap (2*es.length))
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (a b : Fin (2*es.length)) (C : Cut G.node a b) {x : Fin (2*es.length)} (hx : C.Member x) :
    endOf es x = endOf es a := by
  obtain ⟨k,_,hk⟩ := hx
  exact ((ends_same es G hn a x).mp ⟨k,hk⟩).symm

theorem other_vertex_unchanged (es : List (V × V)) (G : Hypermap (2*es.length))
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (a b : Fin (2*es.length)) (C : Cut G.node a b) (x : Fin (2*es.length))
    (hx : endOf es x ≠ endOf es a) :
    target G a b C (endOf es) (Fin.castAdd 2 x) = Sum.inl (endOf es x) := by
  classical
  have hm : ¬ C.Member x := fun h => hx (arc_same_vertex es G hn a b C h)
  rw [target_old G a b C (endOf es) (ends_same es G hn) x,if_neg hm]

noncomputable def edges (es : List (V × V)) (G : Hypermap (2*es.length))
    (a b : Fin (2*es.length)) (hne : a ≠ b) (hnode : Orbit G.node a b) :
    List ((V ⊕ Unit) × (V ⊕ Unit)) :=
  splitEdges G a b (ofOrbit hne hnode) (endOf es)

theorem edges_length (es : List (V × V)) (G : Hypermap (2*es.length))
    (a b : Fin (2*es.length)) (hne : a ≠ b) (hnode : Orbit G.node a b) :
    (edges es G a b hne hnode).length = es.length+1 := edgeList_length _

theorem edges_shape (es : List (V × V)) (G : Hypermap (2*es.length))
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (a b : Fin (2*es.length)) (hne : a ≠ b) (hnode : Orbit G.node a b) :
    edges es G a b hne hnode =
      (List.finRange es.length).map (fun i =>
        (target G a b (ofOrbit hne hnode) (endOf es) (Fin.castAdd 2 ⟨2*i.val,by omega⟩),
         target G a b (ofOrbit hne hnode) (endOf es) (Fin.castAdd 2 ⟨2*i.val+1,by omega⟩))) ++
      [(Sum.inl (endOf es a),Sum.inr ())] := by
  have hab : endOf es b = endOf es a := ((ends_same es G hn a b).mp hnode).symm
  simpa only [edges,hab] using splitEdges_shape G a b (ofOrbit hne hnode) (endOf es) (ends_same es G hn)

theorem planar (es : List (V × V)) (G : Hypermap (2*es.length))
    (hp : IsGraphEdge G.edge)
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (hg : G.Planar) (a b : Fin (2*es.length)) (hne : a ≠ b) (hnode : Orbit G.node a b) :
    PlanarGraph (edges es G a b hne hnode) :=
  planar_splitEdges G a b (graphEdge_involutive hp) hne (ofOrbit hne hnode)
    (endOf es) (ends_same es G hn) hp hg

#print axioms halfEdgeEnd_endOf
#print axioms other_vertex_unchanged
#print axioms edges_shape
#print axioms planar

end CPGPlanarVertexSplit
