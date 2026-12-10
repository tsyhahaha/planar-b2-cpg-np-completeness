import SourceIncidenceTargets
import OwnedEdgeClassification

/-! Exact two-way classification of the actual fully assembled map's edges:
the original matching 1--5 connector edges and every specified patch edge.
The latter still needs its final correspondence with the original I.adj. -/

set_option autoImplicit false

namespace CPGSourceAssembledEdges
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)

def ConnectorEdge (a b : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ r : Fin (occurrenceCount f*3),
    ((F.satInput.normalized P).connector r 1=a ∧ (F.satInput.normalized P).connector r 5=b) ∨
    ((F.satInput.normalized P).connector r 5=a ∧ (F.satInput.normalized P).connector r 1=b)

def PatchEdge (a b : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ v : Node f, ∃ y : Fin (CPGSourcePatchCertificates.family F P C hc v).n,
    (CPGSourcePatchCertificates.family F P C hc v).label y=a ∧
    (CPGSourcePatchCertificates.family F P C hc v).label
      ((CPGSourcePatchCertificates.family F P C hc v).map.edge y)=b

theorem edge_iff
    {S : State (arity f) (CPGSourcePatchLabels.owner F P)
      (CPGSourceInitialState.order F P C hc) Finset.univ}
    (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)
    (a b : (F.satInput.normalized P).Vertex) :
    (∃ x : Fin S.n, S.ends x=Sum.inr a ∧ S.ends (S.map.edge x)=Sum.inr b) ↔
      ConnectorEdge F P a b ∨ PatchEdge F P C hc a b := by
  rw [h.final_edge_iff]
  apply or_congr _ Iff.rfl
  change (∃ z : Fin (occurrenceCount f*6),
    Built.sourceTarget (CPGSourceInitialState.initial F P C hc hg)
      (CPGSourcePatchCertificates.family F P C hc) z=a ∧
    Built.sourceTarget (CPGSourceInitialState.initial F P C hc hg)
      (CPGSourcePatchCertificates.family F P C hc) ((expandedMap P C).edge z)=b) ↔ _
  simp_rw [CPGSourceIncidenceTargets.actual_source_target F P C hc hg]
  exact CPGSourceIncidenceTargets.incidence_edges_iff F P C a b

#print axioms edge_iff

end CPGSourceAssembledEdges
