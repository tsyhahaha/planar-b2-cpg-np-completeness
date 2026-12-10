import SourceRedirectedEdges
import CoreConnectorEdgeDecomposition

/-! The completed actual subdivision family has exactly the original core
adjacency. Active patch edges and all four middle connector edges are included
in both directions, with no change to the vertex type or adjacency predicate. -/

set_option autoImplicit false

namespace CPGSourceCoreEdgeShape
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourceRedirectedEdges CPGSourceSubdivisionFamily

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))

theorem middle_iff (u v : (F.satInput.normalized P).Vertex) :
    CPGCoreConnectorEdgeDecomposition.MiddleEdge (F.satInput.normalized P) u v ↔
      TailEdge F P u v ∨ PrefixEdge F P u v := by
  constructor
  · rintro ⟨r,i,hi⟩
    fin_cases i
    · exact Or.inr ⟨r,0,hi⟩
    · exact Or.inr ⟨r,1,hi⟩
    · exact Or.inr ⟨r,2,hi⟩
    · exact Or.inl ⟨r,hi⟩
  · rintro (⟨r,hr⟩|⟨r,i,hi⟩)
    · exact ⟨r,3,hr⟩
    · exact ⟨r,Fin.castSucc i,hi⟩

theorem adj_partition (u v : (F.satInput.normalized P).Vertex) :
    (F.satInput.normalized P).adj u v=true ↔
      (TailEdge F P u v ∨ ActiveEdge F P u v) ∨ PrefixEdge F P u v := by
  rw [CPGCoreConnectorEdgeDecomposition.adj_iff,middle_iff]
  change (ActiveEdge F P u v ∨ TailEdge F P u v ∨ PrefixEdge F P u v) ↔ _
  tauto

variable (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)
  (T : Family F P C hc hg h Finset.univ) (ht : FamilyBuilt F P C hc hg h T)

include ht in
theorem full_family_adj_iff (u v : (F.satInput.normalized P).Vertex) :
    T.state.Adj u v ↔ (F.satInput.normalized P).adj u v=true := by
  rw [CPGSourceSubdivisionFamily.adj_iff F P C hc hg h T ht]
  change ((∃ x : Fin S.n, End F P C hc hg h x u ∧ End F P C hc hg h (S.map.edge x) v) ∨
    PrefixEdge F P u v) ↔ _
  rw [redirected_edges_iff]
  exact (adj_partition F P u v).symm

#print axioms middle_iff
#print axioms adj_partition
#print axioms full_family_adj_iff

end CPGSourceCoreEdgeShape
