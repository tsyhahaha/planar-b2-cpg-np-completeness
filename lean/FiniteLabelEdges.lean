import PairedMapEdgeTable

/-! Transport a finite paired edge-table characterization through arbitrary
vertex labels. Both directions follow from the checked finite adjacency. -/

set_option autoImplicit false

namespace CPGFiniteLabelEdges
open Complexity Complexity.Planar

theorem edge_iff {e k : Nat} {V : Type} (Q : Hypermap (2*e)) (hp : IsGraphEdge Q.edge)
    (EN : Fin (2*e) → Fin k) (A : Fin k → Fin k → Bool)
    (hs : ∀ x y, ((x,y)∈CPGHalfEdgeTable.edges EN ∨ (y,x)∈CPGHalfEdgeTable.edges EN) ↔ A x y=true)
    (label : Fin k → V) (a b : V) :
    (∃ d : Fin (2*e), label (EN d)=a ∧ label (EN (Q.edge d))=b) ↔
    ∃ x y : Fin k, A x y=true ∧ label x=a ∧ label y=b := by
  constructor
  · rintro ⟨d,ha,hb⟩
    refine ⟨EN d,EN (Q.edge d),?_,ha,hb⟩
    exact (hs _ _).mp ((CPGPairedMapEdgeTable.edge_iff Q hp EN _ _).mpr ⟨d,rfl,rfl⟩)
  · rintro ⟨x,y,hxy,ha,hb⟩
    obtain ⟨d,hd,he⟩ := (CPGPairedMapEdgeTable.edge_iff Q hp EN x y).mp ((hs x y).mpr hxy)
    exact ⟨d,(congrArg label hd).trans ha,(congrArg label he).trans hb⟩

#print axioms edge_iff

end CPGFiniteLabelEdges
