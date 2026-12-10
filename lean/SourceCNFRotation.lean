import SourceRotationCycle
import SourceCNFBridge

/-! Instantiate the full cyclic-order theorem on the actual Grid source
generated from every original CNF. CombOK is discharged by the pinned Grid
theorem for nonempty grids; the zero-column case has no occurrences.
-/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGGridSource
open Complexity.SAT Complexity.Planar Complexity.Planar.Grid Complexity.Planar.Comb CPGBookSource

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "f" => gridCNF W m bits
local notation "L" => (book W m bits).layout (gridScale W m bits)

theorem actual_occurrence_cycle (o : Fin (occurrenceCount f)) :
    2*(combOccurrence f
      (CPGGeometricOccurrenceOrder.next (book W m bits).sat.source.var (L).lower (L).x o)).val =
      rprev ((rot f (occurrenceLiteral f o).var).filter (fun d => decide (d < 2*nM f)))
        (2*(combOccurrence f o).val) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact (occurrenceParts (gridCNF W 0 bits) o).1.elim0
  · exact (formula W m bits).actual_next_dart (grid_pairwise W m bits) (gridCNF_combOK hm bits) o

#print axioms actual_occurrence_cycle

end CPGGridSource

namespace CPGSourceCNF
open Complexity.SAT Complexity.Planar Complexity.Planar.Grid Complexity.Planar.Comb CPGBookSource

variable (f : CNF)
local notation "g" => gridCNF (variableBound f) f.length (bits f)
local notation "S" => CPGGridSource.book (variableBound f) f.length (bits f)
local notation "L" => (S).layout (CPGGridSource.gridScale (variableBound f) f.length (bits f))

theorem actual_occurrence_cycle (o : Fin (occurrenceCount g)) :
    2*(combOccurrence g
      (CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x o)).val =
      rprev ((rot g (occurrenceLiteral g o).var).filter (fun d => decide (d < 2*nM g)))
        (2*(combOccurrence g o).val) :=
  CPGGridSource.actual_occurrence_cycle (variableBound f) f.length (bits f) o

#print axioms actual_occurrence_cycle

end CPGSourceCNF
