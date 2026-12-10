import VertexSplitGraph

/-! Ordinary one-vertex edge subdivision from a singleton node cut.
Only one old dart endpoint is retargeted and one joining edge is appended;
there is no pendant leaf. The chosen dart retains a nontrivial node cycle,
so the operation can be repeated along that same original edge. -/

set_option autoImplicit false

namespace CPGSingleDartSubdivision
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPermutationCut
open CPGVertexSplitGraph CPGVertexSplitRotation

variable {n : Nat} (G : Hypermap n) (a : Fin n) (ha : a≠G.node a)

def singletonCut : Cut G.node a (G.node a) where
  length := 1
  positive := by decide
  hit := rfl
  first := by
    intro k hk
    have h : k=0 := by omega
    subst k
    exact ha

theorem member_iff (x : Fin n) : (singletonCut G a ha).Member x ↔ x=a := by
  constructor
  · rintro ⟨k,hk,hx⟩
    have h : k=0 := by change k<1 at hk; omega
    subst k
    exact hx.symm
  · rintro rfl
    exact ⟨0,by change 0<1; decide,rfl⟩

def retarget {V : Type} (source : Fin n → V) (x : Fin n) : V ⊕ Unit :=
  if x=a then .inr () else .inl (source x)

theorem old_endpoint {V : Type} (source : Fin n → V)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y) (x : Fin n) :
    target G a (G.node a) (singletonCut G a ha) source (Fin.castAdd 2 x)=retarget a source x := by
  rw [target_old G a (G.node a) (singletonCut G a ha) source hs,member_iff]
  by_cases h : x=a <;> simp [retarget,h]

noncomputable def edges {e : Nat} {V : Type} (G : Hypermap (2*e)) (a : Fin (2*e))
    (ha : a≠G.node a) (source : Fin (2*e) → V) : List ((V ⊕ Unit) × (V ⊕ Unit)) :=
  splitEdges G a (G.node a) (singletonCut G a ha) source

theorem exact_edges {e : Nat} {V : Type} (G : Hypermap (2*e)) (a : Fin (2*e))
    (ha : a≠G.node a) (source : Fin (2*e) → V)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y) :
    edges G a ha source=(List.finRange e).map (fun i =>
      (retarget a source ⟨2*i.val,by omega⟩,retarget a source ⟨2*i.val+1,by omega⟩)) ++
      [(Sum.inl (source a),Sum.inr ())] := by
  have hn : source (G.node a)=source a := ((hs a (G.node a)).mp ⟨1,rfl⟩).symm
  unfold edges
  rw [splitEdges_shape G a (G.node a) (singletonCut G a ha) source hs,hn]
  simp only [old_endpoint G a ha source hs]

theorem planar {e : Nat} {V : Type} (G : Hypermap (2*e)) (a : Fin (2*e))
    (ha : a≠G.node a) (source : Fin (2*e) → V)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (he : Function.Involutive G.edge) (hp : IsGraphEdge G.edge) (hg : G.Planar) :
    PlanarGraph (edges G a ha source) :=
  planar_splitEdges G a (G.node a) he ha (singletonCut G a ha) source hs hp hg

theorem selected_next (he : Function.Involutive G.edge) :
    (splitMap G a (G.node a) he ha).node (Fin.castAdd 2 a)=Fin.natAdd n (1 : Fin 2) := by
  simp [ha.symm]

theorem repeatable (he : Function.Involutive G.edge) :
    Fin.castAdd 2 a≠(splitMap G a (G.node a) he ha).node (Fin.castAdd 2 a) := by
  rw [selected_next]
  intro h
  have hv := congrArg Fin.val h
  have hi := a.isLt
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_one] at hv
  omega

#print axioms member_iff
#print axioms exact_edges
#print axioms planar
#print axioms repeatable

end CPGSingleDartSubdivision
