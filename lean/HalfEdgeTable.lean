import PlanarNodeOrbits

/-! Canonical edge tables for paired darts, including an exact disjoint
concatenation interface. Every pair (2i,2i+1) gives one original edge. -/

set_option autoImplicit false

namespace CPGHalfEdgeTable
open Complexity Complexity.Planar CPGPlanarNodeOrbits

def edges {e : Nat} {V : Type} (label : Fin (2*e) → V) : List (V × V) :=
  (List.finRange e).map fun i =>
    (label ⟨2*i.val,by omega⟩,label ⟨2*i.val+1,by omega⟩)

@[simp] theorem length {e : Nat} {V : Type} (label : Fin (2*e) → V) :
    (edges label).length=e := by simp [edges]

theorem end_eq {e : Nat} {V : Type} (label : Fin (2*e) → V) (d : Fin (2*e)) :
    halfEdgeEnd (edges label) d.val=some (label d) := by
  have hb : d.val/2 < (edges label).length := by rw [length]; have := d.isLt; omega
  rw [halfEdgeEnd,List.getElem?_eq_getElem hb]
  simp only [edges,List.getElem_map,List.getElem_finRange,Option.map_some]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one d.val with h0|h1
  · simp only [h0,show Nat.beq 0 0=true from rfl,cond_true]
    congr 1
    apply Fin.ext
    change 2*(d.val/2)=d.val
    omega
  · simp only [h1,show Nat.beq 1 0=false from rfl,cond_false]
    congr 1
    apply Fin.ext
    change 2*(d.val/2)+1=d.val
    omega

theorem map_edges {e : Nat} {V W : Type} (label : Fin (2*e) → V) (f : V → W) :
    edges (f ∘ label)=(edges label).map (fun p => (f p.1,f p.2)) := by
  simp [edges,List.map_map,Function.comp_def]

private theorem append_left {V : Type} (es qs : List (V × V)) (d : Nat)
    (hd : d<2*es.length) : halfEdgeEnd (es++qs) d=halfEdgeEnd es d := by
  unfold halfEdgeEnd
  rw [List.getElem?_append_left (by omega)]

private theorem append_right {V : Type} (es qs : List (V × V)) (d : Nat)
    (hd : 2*es.length≤d) : halfEdgeEnd (es++qs) d=halfEdgeEnd qs (d-2*es.length) := by
  unfold halfEdgeEnd
  rw [List.getElem?_append_right (by omega)]
  have h1 : d/2-es.length=(d-2*es.length)/2 := by omega
  have h2 : (d-2*es.length)%2=d%2 := by omega
  rw [h1,h2]

theorem sum_end {e q : Nat} {V : Type} (old : Fin (2*e) → V) (fresh : Fin (2*q) → V)
    (d : Fin (2*e+2*q)) :
    halfEdgeEnd (edges old++edges fresh) d.val=some (Fin.addCases old fresh d) := by
  induction d using Fin.addCases with
  | left x =>
    rw [append_left _ _ _ (by simp only [length,Fin.val_castAdd]; exact x.isLt)]
    simpa only [Fin.val_castAdd,Fin.addCases_left] using end_eq old x
  | right y =>
    rw [append_right _ _ _ (by simp)]
    simpa only [length,Fin.val_natAdd,Nat.add_sub_cancel_left,Fin.addCases_right] using end_eq fresh y

theorem planar_sum {e q : Nat} {V : Type} (H : Hypermap (2*e+2*q))
    (old : Fin (2*e) → V) (fresh : Fin (2*q) → V)
    (hp : IsGraphEdge H.edge)
    (hn : ∀ x y, Orbit H.node x y ↔ (Fin.addCases old fresh x : V)=Fin.addCases old fresh y)
    (hg : H.Planar) : PlanarGraph (edges old++edges fresh) := by
  unfold PlanarGraph
  rw [List.length_append,length,length,show 2*(e+q)=2*e+2*q by omega]
  refine ⟨H,hp,?_,hg⟩
  intro x y
  rw [sum_end,sum_end,Option.some.injEq]
  exact hn x y

#print axioms end_eq
#print axioms sum_end
#print axioms planar_sum

end CPGHalfEdgeTable
