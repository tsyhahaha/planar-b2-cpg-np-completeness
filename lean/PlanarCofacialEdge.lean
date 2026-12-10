import CofacialEdgeOrbits
import PlanarVertexSplit

/-! Cofacial edge insertion for the actual input edge list. All old edges and
vertex labels are retained, and exactly the specified endpoint pair is appended.
The same-face condition refers to the supplied embedding, not just the graph.
-/

set_option autoImplicit false

namespace CPGPlanarCofacialEdge
open Complexity Complexity.Planar CPGPlanarNodeOrbits
open CPGCofacialEdgeRotation CPGCofacialEdgeOrbits
open CPGVertexSplitGraph CPGPlanarVertexSplit

variable {V : Type}

theorem edgeList_shape (es : List (V × V)) (a b : Fin (2*es.length)) :
    edgeList (ends a b (endOf es)) = es ++ [(endOf es a,endOf es b)] := by
  have hprefix : (List.finRange es.length).map (fun i =>
      (endOf es ⟨2*i.val,by omega⟩,endOf es ⟨2*i.val+1,by omega⟩)) = es := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [endOf,show (2*i+1)/2=i by omega,show Nat.beq 1 0=false by decide]
  unfold edgeList
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  have hz : Fin.natAdd (2*es.length) (0 : Fin 2) =
      (⟨2*es.length,by omega⟩ : Fin (2*es.length+2)) := by apply Fin.ext; simp
  have ho : Fin.natAdd (2*es.length) (1 : Fin 2) =
      (⟨2*es.length+1,by omega⟩ : Fin (2*es.length+2)) := by apply Fin.ext; simp
  have h0 : ends a b (endOf es) ⟨2*es.length,by omega⟩ = endOf es a := by
    rw [←hz]; simp [ends]
  have h1 : ends a b (endOf es) ⟨2*es.length+1,by omega⟩ = endOf es b := by
    rw [←ho]; simp [ends]
  have hp : (List.finRange es.length).map (fun i =>
      (ends a b (endOf es) (Fin.castAdd 2 ⟨2*i.val,by omega⟩),
       ends a b (endOf es) (Fin.castAdd 2 ⟨2*i.val+1,by omega⟩))) = es := by
    simpa only [ends,Fin.addCases_left] using hprefix
  simpa [Function.comp_def,h0,h1] using
    congrArg (fun pre => pre ++ [(endOf es a,endOf es b)]) hp

theorem planar (es : List (V × V)) (G : Hypermap (2*es.length))
    (hp : IsGraphEdge G.edge)
    (hn : ∀ x y, (∃ k, iterate G.node k x = y) ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val)
    (hg : G.Planar) (a b : Fin (2*es.length)) (hne : a ≠ b) (hf : Orbit G.face a b) :
    PlanarGraph (es ++ [(endOf es a,endOf es b)]) := by
  rw [←edgeList_shape es a b]
  apply planar_edgeList (insertMap G a b hne) (ends a b (endOf es))
    (CPGCofacialEdgePlanarity.edge_pairing G a b hne hp)
  · exact node_orbit_iff_ends G a b hne (endOf es) (ends_same es G hn)
  · exact CPGCofacialEdgePlanarity.planar_of_same_face G a b hne hf hp hg

#print axioms edgeList_shape
#print axioms planar

end CPGPlanarCofacialEdge
