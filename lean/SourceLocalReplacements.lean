import SourceNormalizedIncidencePlanarity
import FormulaClauseReplacement

/-! Every original CNF has one actual normalized planar source map on which
all original variable/implication/original-clause single replacements have
verified compatible ports. This does not perform the simultaneous assembly. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_all_local_replacements :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m bits))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
      (expandedMap P C).Planar ∧
      (∀ o, (CPGCorePortReplacement.positiveMap P C o).Planar ∧
        (CPGCorePortReplacement.negativeMap P C o).Planar ∧
        (CPGCorePortReplacement.implicationMap P C o).Planar) ∧
      CPGFormulaClauseReplacement.AllClausesPlanar F P C hc := by
  obtain ⟨C,hg,hc⟩ := actual_normalization_source_map W m bits
  have hc' : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y := hc
  have hn := CPGNormalizedIncidencePlanarity.planar P C hg
  refine ⟨C,hc',hn,?_,?_⟩
  · intro o
    exact ⟨CPGCorePortReplacement.positive_planar P C o hn,
      CPGCorePortReplacement.negative_planar P C o hn,
      CPGCorePortReplacement.implication_planar P C o hn⟩
  · exact CPGFormulaClauseReplacement.all_clauses_planar F P C hc' hn

#print axioms actual_all_local_replacements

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

theorem actual_all_local_replacements :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m (bits f)))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
      (expandedMap P C).Planar ∧
      (∀ o, (CPGCorePortReplacement.positiveMap P C o).Planar ∧
        (CPGCorePortReplacement.negativeMap P C o).Planar ∧
        (CPGCorePortReplacement.implicationMap P C o).Planar) ∧
      CPGFormulaClauseReplacement.AllClausesPlanar F P C hc :=
  CPGGridSource.actual_all_local_replacements W m (bits f)

#print axioms actual_all_local_replacements

end CPGSourceCNF
