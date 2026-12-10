import SourceNormalizedIncidencePlanarity
import PlanarGraphRelabel

/-! Planarity with the original normalized instance's actual finite vertex
labels. The edge list contains every occurrence exactly once; the positive
implication incidence is oriented clause-to-variable. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid CPGBookSource

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "f" => gridCNF W m bits
local notation "I" => normalized W m bits

def normalizedIncidenceEdges :=
  (List.finRange (occurrenceCount f*3)).map (fun r =>
    if (finProdFinEquiv.symm r).2=2 then
      ((Sum.inr ((I).clause r),Sum.inl ((I).var r)) :
        (Fin (occurrenceCount f) ⊕ Fin ((f).length+occurrenceCount f)) ×
        (Fin (occurrenceCount f) ⊕ Fin ((f).length+occurrenceCount f)))
    else (Sum.inl ((I).var r),Sum.inr ((I).clause r)))

theorem normalizedIncidenceEdges_length :
    (normalizedIncidenceEdges W m bits).length=occurrenceCount f*3 := by
  simp [normalizedIncidenceEdges]

theorem actual_normalized_graph_planar : PlanarGraph (normalizedIncidenceEdges W m bits) := by
  unfold normalizedIncidenceEdges
  rw [←actual_normalized_incidence_exact W m bits]
  apply CPGPlanarGraphRelabel.planar_map
  · exact (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).injective
  · exact actual_normalized_incidence_planar W m bits

#print axioms actual_normalized_graph_planar

end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT Complexity.Planar

theorem actual_normalized_graph_planar (f : CNF) :
    PlanarGraph (CPGGridSource.normalizedIncidenceEdges (variableBound f) f.length (bits f)) :=
  CPGGridSource.actual_normalized_graph_planar (variableBound f) f.length (bits f)

#print axioms actual_normalized_graph_planar

end CPGSourceCNF
