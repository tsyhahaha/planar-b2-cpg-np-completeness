import SourceOccurrenceDarts
import PairedSourceRotation
import NormalizedIncidenceGraph

/-! Instantiate occurrence normalization on the actual Grid source of every
original CNF. Its source permutation and clause cycles are recovered from the
same already-verified planar embedding. No satisfiability premise is used. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGBookSource CPGPlanarNodeOrbits CPGNormalizedIncidenceRotation CPGSourceOccurrenceDarts

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "f" => gridCNF W m bits
local notation "S" => book W m bits
local notation "L" => (S).layout (gridScale W m bits)
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_normalization_source_map :
    ∃ C : Equiv.Perm (Fin (occurrenceCount f)),
      (sourceMap P C).Planar ∧
      ∀ o p, Orbit C o p ↔ (S).sat.source.clause o=(S).sat.source.clause p := by
  obtain ⟨G,he,hn,hg,_,_,hv⟩ := actual_ordered_embedding W m bits
  let F := formula W m bits
  let e := incidenceEquiv F
  let H := CPGHypermapReindex.reindex G e
  have hp : IsGraphEdge H.edge := reindex_pairing F G he
  have hvar (o : Fin (occurrenceCount f)) : H.node (dart (P o) 0)=dart o 0 := by
    apply e.injective
    change e (e.symm (G.node (e (dart (P o) 0))))=e (dart o 0)
    rw [Equiv.apply_symm_apply]
    change G.node (incidenceEquiv F (dart (P o) 0))=incidenceEquiv F (dart o 0)
    rw [variable_dart,variable_dart]
    exact hv o
  obtain ⟨C,hC⟩ := CPGPairedSourceRotation.exists_clause_permutation H P hp hvar
  refine ⟨C,?_,?_⟩
  · rw [hC]
    exact (CPGHypermapReindex.planar_iff G e).mpr hg
  · intro o p
    rw [←CPGPairedSourceRotation.clause_orbit P C o p,hC]
    change Orbit (CPGHypermapReindex.perm e G.node) (dart o 1) (dart p 1) ↔ _
    rw [CPGHypermapReindex.orbit_perm,hn]
    change halfEdgeEnd (incidenceGraph f) (incidenceEquiv F (dart o 1)).val=
        halfEdgeEnd (incidenceGraph f) (incidenceEquiv F (dart p 1)).val ↔
      (occurrenceParts f o).1=(occurrenceParts f p).1
    rw [clause_end,clause_end]
    simp only [Option.some.injEq,Sum.inr.injEq,Fin.ext_iff]

theorem actual_normalized_incidence_planar :
    PlanarGraph (CPGNormalizedIncidenceGraph.edges P (S).sat.source.clause) := by
  obtain ⟨C,hg,hc⟩ := actual_normalization_source_map W m bits
  exact CPGNormalizedIncidenceGraph.planar P C (S).sat.source.clause hc hg

theorem actual_normalized_incidence_exact :
    (CPGNormalizedIncidenceGraph.edges P (S).sat.source.clause).map
      (fun e => (Sum.map id finSumFinEquiv e.1,Sum.map id finSumFinEquiv e.2)) =
      (List.finRange (occurrenceCount f*3)).map (fun r =>
        let I := normalized W m bits
        if (finProdFinEquiv.symm r).2=2 then (Sum.inr (I.clause r),Sum.inl (I.var r))
        else (Sum.inl (I.var r),Sum.inr (I.clause r))) :=
  CPGNormalizedIncidenceGraph.exact_normalized_edges P (S).sat

#print axioms actual_normalization_source_map
#print axioms actual_normalized_incidence_planar
#print axioms actual_normalized_incidence_exact

end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid CPGBookSource

variable (f : CNF)
local notation "W" => variableBound f
local notation "m" => f.length
local notation "S" => CPGGridSource.book W m (bits f)
local notation "L" => (S).layout (CPGGridSource.gridScale W m (bits f))
local notation "P" => CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x

theorem actual_normalized_incidence_planar :
    PlanarGraph (CPGNormalizedIncidenceGraph.edges P (S).sat.source.clause) :=
  CPGGridSource.actual_normalized_incidence_planar W m (bits f)

#print axioms actual_normalized_incidence_planar

end CPGSourceCNF
