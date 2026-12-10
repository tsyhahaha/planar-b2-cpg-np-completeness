import SourcePatchAssembly
import SourceAssembledEdges
import OwnedSubdivisionReadiness

/-! The actual all-node assembly now carries its exact incidence/patch edge
classification and ordinary-subdivision readiness, for every original CNF.
No original-core adjacency or polynomial-time theorem is asserted here. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGSourceAssemblyTracked
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

def Tracked (hg : (expandedMap P C).Planar) : Prop :=
  ∃ S : State (arity f) (CPGSourcePatchLabels.owner F P)
      (CPGSourceInitialState.order F P C hc) Finset.univ,
  ∃ h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S,
    S.map.Planar ∧
    (∀ a b : (F.satInput.normalized P).Vertex,
      (∃ x : Fin S.n, S.ends x=Sum.inr a ∧ S.ends (S.map.edge x)=Sum.inr b) ↔
      CPGSourceAssembledEdges.ConnectorEdge F P a b ∨ CPGSourceAssembledEdges.PatchEdge F P C hc a b) ∧
    (∀ x : Fin (occurrenceCount f*6), S.map.node (h.initialDart x)≠h.initialDart x)

theorem tracked (hg : (expandedMap P C).Planar) : Tracked F P C hc hg := by
  obtain ⟨S,hS,_,_⟩ := exists_full (CPGSourceInitialState.initial F P C hc hg)
    (CPGSourcePatchCertificates.family F P C hc)
  exact ⟨S,hS,S.planar,CPGSourceAssembledEdges.edge_iff F P C hc hg hS,
    hS.final_original_nonfixed⟩

#print axioms tracked

end CPGSourceAssemblyTracked

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_tracked_assembly :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m bits))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
    ∃ hg : (expandedMap P C).Planar, CPGSourceAssemblyTracked.Tracked F P C hc hg := by
  obtain ⟨C,hg,hc⟩ := actual_normalization_source_map W m bits
  have hc' : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y := hc
  have hn := CPGNormalizedIncidencePlanarity.planar P C hg
  exact ⟨C,hc',hn,CPGSourceAssemblyTracked.tracked F P C hc' hn⟩

#print axioms actual_tracked_assembly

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

theorem actual_tracked_assembly :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m (bits f)))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
    ∃ hg : (expandedMap P C).Planar, CPGSourceAssemblyTracked.Tracked F P C hc hg :=
  CPGGridSource.actual_tracked_assembly W m (bits f)

#print axioms actual_tracked_assembly

end CPGSourceCNF
