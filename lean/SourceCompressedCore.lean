import SourceAssembledGraph
import SourcePatchEdgeShape

/-! A finite planar graph for the exact compressed original SAT core.
The only change from the original core is omission of connector vertices
2/3/4 and replacement of the corresponding path by a single 1--5 edge.
No theorem about the final, uncompressed graph or running time is asserted. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGSourceCompressedCore
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P : Equiv.Perm (Fin (occurrenceCount f)))

def Adj (a b : (F.satInput.normalized P).Vertex) : Prop :=
  CPGSourceAssembledEdges.ConnectorEdge F P a b ∨
    CPGCorePatchCoverage.Active (F.satInput.normalized P) a ∧
    CPGCorePatchCoverage.Active (F.satInput.normalized P) b ∧
    (F.satInput.normalized P).adj a b=true

def GraphWitness : Prop :=
  ∃ es : List ((F.satInput.normalized P).Vertex × (F.satInput.normalized P).Vertex),
    PlanarGraph es ∧ ∀ a b, ((a,b)∈es ∨ (b,a)∈es) ↔ Adj F P a b

variable (C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

theorem edge_iff (hg : (expandedMap P C).Planar)
    {S : State (arity f) (CPGSourcePatchLabels.owner F P)
      (CPGSourceInitialState.order F P C hc) Finset.univ}
    (h : Built (CPGSourceInitialState.initial F P C hc hg)
      (CPGSourcePatchCertificates.family F P C hc) S)
    (a b : (F.satInput.normalized P).Vertex) :
    (∃ x : Fin S.n, S.ends x=Sum.inr a ∧ S.ends (S.map.edge x)=Sum.inr b) ↔ Adj F P a b := by
  rw [CPGSourceAssembledEdges.edge_iff F P C hc hg h a b,
    CPGSourcePatchEdgeShape.patch_edges_iff]
  rfl

theorem of_assembled (h : CPGSourceAssembledGraph.GraphWitness F P C hc) :
    GraphWitness F P := by
  obtain ⟨es,hp,he⟩ := h
  refine ⟨es,hp,?_⟩
  intro a b
  rw [he,CPGSourcePatchEdgeShape.patch_edges_iff]
  rfl

include hc in
theorem exists_graph (hg : (expandedMap P C).Planar) : GraphWitness F P :=
  of_assembled F P C hc (CPGSourceAssembledGraph.exists_graph F P C hc hg)

#print axioms edge_iff
#print axioms of_assembled
#print axioms exists_graph

end CPGSourceCompressedCore

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_compressed_core : CPGSourceCompressedCore.GraphWitness F P := by
  obtain ⟨C,hc,h⟩ := actual_assembled_graph W m bits
  exact CPGSourceCompressedCore.of_assembled F P C hc h

#print axioms actual_compressed_core

end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource

variable (f : CNF)
local notation "W" => variableBound f
local notation "m" => f.length
local notation "F" => CPGGridSource.formula W m (bits f)
local notation "S" => CPGGridSource.book W m (bits f)
local notation "L" => (S).layout (CPGGridSource.gridScale W m (bits f))
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_compressed_core : CPGSourceCompressedCore.GraphWitness F P :=
  CPGGridSource.actual_compressed_core W m (bits f)

#print axioms actual_compressed_core

end CPGSourceCNF
