import SourcePatchCertificates
import MultiportOwnedIteration
import SourceNormalizedIncidencePlanarity

/-! All original variable and clause nodes can now be replaced together in
the actual source map. The resulting planar map has only original core vertex
labels and a derivation by the specified patches. Identification of its exact
edge list and the three subdivisions per connector are separate obligations;
this module does not yet assert planarity of I.adj. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGSourcePatchAssembly
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

def Assembled (hg : (expandedMap P C).Planar) : Prop :=
  ∃ S : State (arity f) (CPGSourcePatchLabels.owner F P)
      (CPGSourceInitialState.order F P C hc) Finset.univ,
    Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S ∧
    S.map.Planar ∧
    S.e=occurrenceCount f*3+∑ v, (CPGSourcePatchCertificates.family F P C hc v).e ∧
    ∀ x, ∃ a : (F.satInput.normalized P).Vertex, S.ends x=Sum.inr a

theorem assembled (hg : (expandedMap P C).Planar) : Assembled F P C hc hg := by
  obtain ⟨S,hS,he,hl⟩ := exists_full (CPGSourceInitialState.initial F P C hc hg)
    (CPGSourcePatchCertificates.family F P C hc)
  exact ⟨S,hS,S.planar,he,hl⟩

#print axioms assembled

end CPGSourcePatchAssembly

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "F" => formula W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_patch_assembly :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m bits))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
    ∃ hg : (expandedMap P C).Planar, CPGSourcePatchAssembly.Assembled F P C hc hg := by
  obtain ⟨C,hg,hc⟩ := actual_normalization_source_map W m bits
  have hc' : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y := hc
  have hn := CPGNormalizedIncidencePlanarity.planar P C hg
  exact ⟨C,hc',hn,CPGSourcePatchAssembly.assembled F P C hc' hn⟩

#print axioms actual_patch_assembly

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

theorem actual_patch_assembly :
    ∃ C : Equiv.Perm (Fin (occurrenceCount (gridCNF W m (bits f)))),
    ∃ hc : ∀ x y, Orbit C x y ↔ (F).satInput.source.clause x=(F).satInput.source.clause y,
    ∃ hg : (expandedMap P C).Planar, CPGSourcePatchAssembly.Assembled F P C hc hg :=
  CPGGridSource.actual_patch_assembly W m (bits f)

#print axioms actual_patch_assembly

end CPGSourceCNF
