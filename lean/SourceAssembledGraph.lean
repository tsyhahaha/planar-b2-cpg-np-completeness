import SourceAssemblyTracked
import PairedMapEdgeTable

/-! An explicit finite planar edge-list witness over the unchanged I.Vertex,
with exactly the connector 1--5 edges and specified patch edges. The edge
relation is two-way; no left-side source labels or dummy defaults are used. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGSourceAssembledGraph
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

def GraphWitness : Prop := ∃ es : List ((F.satInput.normalized P).Vertex × (F.satInput.normalized P).Vertex),
  PlanarGraph es ∧ ∀ a b, ((a,b)∈es ∨ (b,a)∈es) ↔
    CPGSourceAssembledEdges.ConnectorEdge F P a b ∨ CPGSourceAssembledEdges.PatchEdge F P C hc a b

theorem exists_graph (hg : (expandedMap P C).Planar) : GraphWitness F P C hc := by
  classical
  obtain ⟨S,h,_,_,_⟩ := CPGSourceAssemblyTracked.tracked F P C hc hg
  let label (x : Fin S.n) : (F.satInput.normalized P).Vertex := Classical.choose (full_no_source S x)
  have hl (x : Fin S.n) : S.ends x=Sum.inr (label x) := Classical.choose_spec (full_no_source S x)
  have hn (x y : Fin S.n) : Orbit S.map.node x y ↔ label x=label y := by
    rw [S.orbit,hl,hl,Sum.inr.injEq]
  obtain ⟨es,hp,he⟩ := CPGPairedMapEdgeTable.exists_realization S.map S.even S.pairing label hn S.planar
  refine ⟨es,hp,?_⟩
  intro a b
  calc
    ((a,b)∈es ∨ (b,a)∈es) ↔ ∃ x : Fin S.n, label x=a ∧ label (S.map.edge x)=b := he a b
    _ ↔ ∃ x : Fin S.n, S.ends x=Sum.inr a ∧ S.ends (S.map.edge x)=Sum.inr b := by
      simp only [hl,Sum.inr.injEq]
    _ ↔ CPGSourceAssembledEdges.ConnectorEdge F P a b ∨
        CPGSourceAssembledEdges.PatchEdge F P C hc a b := CPGSourceAssembledEdges.edge_iff F P C hc hg h a b

#print axioms exists_graph

end CPGSourceAssembledGraph

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_assembled_graph :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m bits))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
      CPGSourceAssembledGraph.GraphWitness F P C hc := by
  obtain ⟨C,hg,hc⟩ := actual_normalization_source_map W m bits
  have hc' : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y := hc
  have hn := CPGNormalizedIncidencePlanarity.planar P C hg
  exact ⟨C,hc',CPGSourceAssembledGraph.exists_graph F P C hc' hn⟩

#print axioms actual_assembled_graph

end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation

variable (f : CNF)
local notation "W" => variableBound f
local notation "m" => f.length
local notation "F" => CPGGridSource.formula W m (bits f)
local notation "S" => CPGGridSource.book W m (bits f)
local notation "L" => (S).layout (CPGGridSource.gridScale W m (bits f))
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_assembled_graph :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m (bits f)))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
      CPGSourceAssembledGraph.GraphWitness F P C hc :=
  CPGGridSource.actual_assembled_graph W m (bits f)

#print axioms actual_assembled_graph

end CPGSourceCNF
