import VertexSplitOrbits

/-! Realize the vertex split as an actual edge list. Original endpoints on
the chosen arc move to one fresh vertex, other endpoints keep their original
vertex labels, and exactly one new edge joins the two split parts. -/

set_option autoImplicit false

namespace CPGVertexSplitGraph
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPermutationCut
open CPGVertexSplitRotation CPGVertexSplitPlanarity CPGVertexSplitOrbits

variable {n : Nat} {V : Type} (G : Hypermap n) (a b : Fin n) (C : Cut G.node a b)

noncomputable def target (ends : Fin n → V) (x : Fin (n+2)) : V ⊕ Unit :=
  (nodeLabel G a b C x).map ends id

private theorem cmin_fixed (x : Fin n) : cmin G.node (cmin G.node x) = cmin G.node x := by
  obtain ⟨k,_,hk⟩ := cmin_mem (p := G.node) x
  have h := cmin_iterate (hm_node_inj G) x k
  rw [hk] at h
  exact h

theorem label_fixed {x : Fin (n+2)} {r : Fin n} (hr : nodeLabel G a b C x = .inl r) :
    cmin G.node r = r := by
  classical
  induction x using Fin.addCases with
  | left x =>
    by_cases hx : C.Member x
    · simp [nodeLabel,hx] at hr
    · have he : cmin G.node x = r := by simpa [nodeLabel,hx] using hr
      rw [←he]
      exact cmin_fixed G x
  | right y =>
    by_cases hy : y = 0
    · have he : cmin G.node b = r := by simpa [nodeLabel,hy] using hr
      rw [←he]
      exact cmin_fixed G b
    · simp [nodeLabel,hy] at hr

theorem target_eq_iff (ends : Fin n → V)
    (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y) (x y : Fin (n+2)) :
    target G a b C ends x = target G a b C ends y ↔ nodeLabel G a b C x = nodeLabel G a b C y := by
  constructor
  · intro h
    cases hx : nodeLabel G a b C x with
    | inl u =>
      cases hy : nodeLabel G a b C y with
      | inl v =>
        have he : ends u = ends v := by simpa [target,hx,hy] using h
        have hc := (orbit_iff_cmin (hm_node_inj G) u v).mp ((hends u v).mpr he)
        rw [label_fixed G a b C hx,label_fixed G a b C hy] at hc
        exact congrArg Sum.inl hc
      | inr v => simp [target,hx,hy] at h
    | inr u =>
      cases hy : nodeLabel G a b C y with
      | inl v => simp [target,hx,hy] at h
      | inr v => congr
  · exact congrArg (Sum.map ends id)

theorem ends_cmin (ends : Fin n → V)
    (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y) (x : Fin n) :
    ends (cmin G.node x) = ends x := by
  obtain ⟨k,_,hk⟩ := cmin_mem (p := G.node) x
  exact ((hends x _).mp ⟨k,hk⟩).symm

open Classical in
theorem target_old (ends : Fin n → V)
    (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y) (x : Fin n) :
    target G a b C ends (Fin.castAdd 2 x) =
      (if C.Member x then Sum.inr () else Sum.inl (ends x)) := by
  classical
  by_cases hx : C.Member x <;> simp [target,nodeLabel,hx,ends_cmin G ends hends]

theorem target_fresh (ends : Fin n → V)
    (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y) (y : Fin 2) :
    target G a b C ends (Fin.natAdd n y) =
      (if y=0 then Sum.inl (ends b) else Sum.inr ()) := by
  by_cases hy : y=0 <;> simp [target,nodeLabel,hy,ends_cmin G ends hends]

def edgeList {e : Nat} {W : Type} (label : Fin (2*e+2) → W) : List (W × W) :=
  (List.finRange (e+1)).map fun i =>
    (label ⟨2*i.val,by omega⟩,label ⟨2*i.val+1,by omega⟩)

theorem edgeList_length {e : Nat} {W : Type} (label : Fin (2*e+2) → W) :
    (edgeList label).length = e+1 := by simp [edgeList]

theorem edgeList_end {e : Nat} {W : Type} (label : Fin (2*e+2) → W) (d : Fin (2*e+2)) :
    halfEdgeEnd (edgeList label) d.val = some (label d) := by
  have hi : d.val/2 < e+1 := by have := d.isLt; omega
  have hb : d.val/2 < (edgeList label).length := by rw [edgeList_length]; exact hi
  rw [halfEdgeEnd,List.getElem?_eq_getElem hb]
  simp only [edgeList,List.getElem_map,List.getElem_finRange,Option.map_some]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one d.val with h0|h1
  · simp only [h0,show Nat.beq 0 0 = true by decide,Bool.cond_true]
    congr 1
    apply Fin.ext
    change 2*(d.val/2) = d.val
    omega
  · simp only [h1,show Nat.beq 1 0 = false by decide,Bool.cond_false]
    congr 1
    apply Fin.ext
    change 2*(d.val/2)+1 = d.val
    omega

theorem planar_edgeList {e : Nat} {W : Type} (H : Hypermap (2*e+2))
    (label : Fin (2*e+2) → W) (hp : IsGraphEdge H.edge)
    (hn : ∀ x y, Orbit H.node x y ↔ label x = label y) (hg : H.Planar) :
    PlanarGraph (edgeList label) := by
  unfold PlanarGraph
  rw [edgeList_length,show 2*(e+1)=2*e+2 by omega]
  refine ⟨H,hp,?_,hg⟩
  intro x y
  rw [edgeList_end,edgeList_end,Option.some.injEq]
  exact hn x y

noncomputable def splitEdges {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (C : Cut G.node a b) (ends : Fin (2*e) → V) : List ((V ⊕ Unit) × (V ⊕ Unit)) :=
  edgeList (target G a b C ends)

theorem splitEdges_shape {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (C : Cut G.node a b) (ends : Fin (2*e) → V)
    (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y) :
    splitEdges G a b C ends =
      (List.finRange e).map (fun i =>
        (target G a b C ends (Fin.castAdd 2 ⟨2*i.val,by omega⟩),
         target G a b C ends (Fin.castAdd 2 ⟨2*i.val+1,by omega⟩))) ++
      [(Sum.inl (ends b),Sum.inr ())] := by
  unfold splitEdges edgeList
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  have h0 := target_fresh G a b C ends hends 0
  have h1 := target_fresh G a b C ends hends 1
  have hz : Fin.natAdd (2*e) (0 : Fin 2) = (⟨2*e,by omega⟩ : Fin (2*e+2)) := by
    apply Fin.ext
    simp
  have ho : Fin.natAdd (2*e) (1 : Fin 2) = (⟨2*e+1,by omega⟩ : Fin (2*e+2)) := by
    apply Fin.ext
    simp
  rw [hz] at h0
  rw [ho] at h1
  have hp : (target G a b C ends ⟨2*e,by omega⟩,target G a b C ends ⟨2*e+1,by omega⟩) =
      (Sum.inl (ends b),Sum.inr ()) := Prod.ext (by simpa using h0) (by simpa using h1)
  simpa using congrArg (fun pair =>
    (List.finRange e).map (fun i =>
      (target G a b C ends (Fin.castAdd 2 ⟨2*i.val,by omega⟩),
       target G a b C ends (Fin.castAdd 2 ⟨2*i.val+1,by omega⟩))) ++ [pair])
    hp

theorem planar_splitEdges {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (he : Function.Involutive G.edge) (hne : a ≠ b) (C : Cut G.node a b)
    (ends : Fin (2*e) → V) (hends : ∀ x y, Orbit G.node x y ↔ ends x = ends y)
    (hp : IsGraphEdge G.edge) (hg : G.Planar) : PlanarGraph (splitEdges G a b C ends) := by
  apply planar_edgeList (splitMap G a b he hne) (target G a b C ends)
    (edge_pairing G a b he hne hp)
  · intro x y
    exact (node_orbit_iff G a b he hne C x y).trans (target_eq_iff G a b C ends hends x y).symm
  · exact planar_of_cut G a b he hne C hp hg

#print axioms target_eq_iff
#print axioms target_old
#print axioms target_fresh
#print axioms edgeList_end
#print axioms splitEdges_shape
#print axioms planar_splitEdges

end CPGVertexSplitGraph
