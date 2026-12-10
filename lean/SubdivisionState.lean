import SubdivisionLabelTransfer
import PairedMapEdgeTable

/-! A paired planar map with exact fixed-vertex endpoint labels. Subdivision
adds one fresh original label while preserving planarity, exact node orbits,
old edge pairing, and every old nonfixed dart. -/

set_option autoImplicit false

namespace CPGSubdivisionState
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGVertexSplitRotation CPGSingleDartSubdivision

structure State (V : Type) where
  n : Nat
  e : Nat
  even : n=2*e
  map : Hypermap n
  pairing : IsGraphEdge map.edge
  planar : map.Planar
  label : Fin n → V
  orbit : ∀ x y, Orbit map.node x y ↔ label x=label y

private theorem split_pairing {n e : Nat} (hn : n=2*e) (G : Hypermap n)
    (hp : IsGraphEdge G.edge) (a : Fin n) (ha : a≠G.node a) :
    IsGraphEdge (splitMap G a (G.node a) (graphEdge_involutive hp) ha).edge := by
  subst n
  exact CPGVertexSplitPlanarity.edge_pairing G a (G.node a) (graphEdge_involutive hp) ha hp

private theorem split_planar {n e : Nat} (hn : n=2*e) (G : Hypermap n)
    (hp : IsGraphEdge G.edge) (hg : G.Planar) (a : Fin n) (ha : a≠G.node a) :
    (splitMap G a (G.node a) (graphEdge_involutive hp) ha).Planar := by
  subst n
  exact CPGVertexSplitPlanarity.planar_of_cut G a (G.node a) (graphEdge_involutive hp)
    ha (singletonCut G a ha) hp hg

namespace State
variable {V : Type} (S : State V)

def Adj (u v : V) : Prop := ∃ x : Fin S.n, S.label x=u ∧ S.label (S.map.edge x)=v

noncomputable def subdivide (a : Fin S.n) (ha : a≠S.map.node a) (w : V)
    (hf : ∀ d, S.label d≠w) : State V where
  n := S.n+2
  e := S.e+1
  even := by rw [S.even]; omega
  map := splitMap S.map a (S.map.node a) (graphEdge_involutive S.pairing) ha
  pairing := split_pairing S.even S.map S.pairing a ha
  planar := split_planar S.even S.map S.pairing S.planar a ha
  label := CPGSubdivisionLabelTransfer.label S.map a ha S.label w
  orbit := CPGSubdivisionLabelTransfer.label_orbit S.map a ha S.label
    (graphEdge_involutive S.pairing) S.orbit w hf

variable (a : Fin S.n) (ha : a≠S.map.node a) (w : V) (hf : ∀ d, S.label d≠w)
local notation "T" => S.subdivide a ha w hf

theorem edge_old (x : Fin S.n) : (T).map.edge (Fin.castAdd 2 x)=Fin.castAdd 2 (S.map.edge x) :=
  CPGVertexSplitRotation.edge_old S.map a (S.map.node a) (graphEdge_involutive S.pairing) ha x

theorem edge_fresh (y : Fin 2) : (T).map.edge (Fin.natAdd S.n y)=Fin.natAdd S.n (if y=0 then 1 else 0) :=
  CPGVertexSplitRotation.edge_fresh S.map a (S.map.node a) (graphEdge_involutive S.pairing) ha y

theorem label_old (x : Fin S.n) : (T).label (Fin.castAdd 2 x)=(if x=a then w else S.label x) :=
  CPGSubdivisionLabelTransfer.label_old S.map a ha S.label S.orbit w x

theorem label_fresh (y : Fin 2) : (T).label (Fin.natAdd S.n y)=(if y=0 then S.label a else w) :=
  CPGSubdivisionLabelTransfer.label_fresh S.map a ha S.label S.orbit w y

theorem label_support (x : Fin (T).n) : (T).label x=w ∨ ∃ d : Fin S.n, S.label d=(T).label x :=
  CPGSubdivisionLabelTransfer.label_support S.map a ha S.label w x

theorem old_nonfixed (x : Fin S.n) (hx : x≠S.map.node x) :
    Fin.castAdd 2 x≠(T).map.node (Fin.castAdd 2 x) :=
  CPGSubdivisionLabelTransfer.old_nonfixed S.map a (S.map.node a)
    (graphEdge_involutive S.pairing) ha x hx

theorem adj_iff (u v : V) : (T).Adj u v ↔
    (∃ x : Fin S.n, (if x=a then w else S.label x)=u ∧
      (if S.map.edge x=a then w else S.label (S.map.edge x))=v) ∨
    (S.label a=u ∧ w=v) ∨ (w=u ∧ S.label a=v) := by
  constructor
  · rintro ⟨x,hu,hv⟩
    induction x using Fin.addCases with
    | left x =>
      left
      rw [label_old] at hu
      rw [edge_old,label_old] at hv
      exact ⟨x,hu,hv⟩
    | right y =>
      right
      rw [label_fresh] at hu
      rw [edge_fresh,label_fresh] at hv
      fin_cases y
      · exact Or.inl ⟨by simpa using hu,by simpa using hv⟩
      · exact Or.inr ⟨by simpa using hu,by simpa using hv⟩
  · rintro (⟨x,hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩)
    · exact ⟨Fin.castAdd 2 x,by rw [label_old]; exact hu,
        by rw [edge_old,label_old]; exact hv⟩
    · exact ⟨Fin.natAdd S.n 0,by rw [label_fresh]; simpa using hu,
        by rw [edge_fresh,label_fresh]; simpa using hv⟩
    · exact ⟨Fin.natAdd S.n 1,by rw [label_fresh]; simpa using hu,
        by rw [edge_fresh,label_fresh]; simpa using hv⟩

theorem exists_graph : ∃ es : List (V × V), PlanarGraph es ∧
    ∀ u v, ((u,v)∈es ∨ (v,u)∈es) ↔ S.Adj u v :=
  CPGPairedMapEdgeTable.exists_realization S.map S.even S.pairing S.label S.orbit S.planar

#print axioms subdivide
#print axioms label_support
#print axioms old_nonfixed
#print axioms adj_iff
#print axioms exists_graph

end State
end CPGSubdivisionState
