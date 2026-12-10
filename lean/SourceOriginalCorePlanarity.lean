import SourceCoreEdgeShape

/-! A finite planar edge list for the unchanged original SAT core, for every
actual input CNF. This closes the compressed-core/subdivision identification;
the result has no satisfiability, connectivity or nonempty-input premise. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGSourceOriginalCorePlanarity
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))

def GraphWitness : Prop :=
  ∃ es : List ((F.satInput.normalized P).Vertex × (F.satInput.normalized P).Vertex),
    PlanarGraph es ∧ ∀ u v, ((u,v)∈es ∨ (v,u)∈es) ↔ (F.satInput.normalized P).adj u v=true

variable (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

theorem of_assembled (hg : (expandedMap P C).Planar)
    {S : State (arity f) (CPGSourcePatchLabels.owner F P)
      (CPGSourceInitialState.order F P C hc) Finset.univ}
    (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S) :
    GraphWitness F P := by
  obtain ⟨T,ht⟩ := CPGSourceSubdivisionFamily.exists_full F P C hc hg h
  obtain ⟨es,hp,he⟩ := T.state.exists_graph
  exact ⟨es,hp,fun u v => (he u v).trans
    (CPGSourceCoreEdgeShape.full_family_adj_iff F P C hc hg h T ht u v)⟩

include hc in
theorem exists_graph (hg : (expandedMap P C).Planar) : GraphWitness F P := by
  obtain ⟨S,h,_⟩ := CPGSourceAssemblyTracked.tracked F P C hc hg
  exact of_assembled F P C hc hg h

#print axioms of_assembled
#print axioms exists_graph

end CPGSourceOriginalCorePlanarity

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid CPGBookSource

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_core_planar :
    ∃ es : List ((normalized W m bits).Vertex × (normalized W m bits).Vertex),
      PlanarGraph es ∧ ∀ u v, ((u,v)∈es ∨ (v,u)∈es) ↔ (normalized W m bits).adj u v=true := by
  obtain ⟨C,hc,hg,_,h,_⟩ := actual_tracked_assembly W m bits
  exact CPGSourceOriginalCorePlanarity.of_assembled F P C hc hg h

#print axioms actual_core_planar
end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT

theorem actual_core_planar (f : CNF) :
    ∃ es : List ((normalized f).Vertex × (normalized f).Vertex),
      PlanarGraph es ∧ ∀ u v, ((u,v)∈es ∨ (v,u)∈es) ↔ (normalized f).adj u v=true :=
  CPGGridSource.actual_core_planar (variableBound f) f.length (bits f)

#print axioms actual_core_planar
end CPGSourceCNF
