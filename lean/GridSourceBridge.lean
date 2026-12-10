import FormulaOccurrenceCounts
import BookIncidenceVertices
import Complexity.Planar.GridSat

/-! Instantiate the incidence construction on the pinned source library's
actual Grid CNF. The short clause-length proof below is adapted from
Complexity/Planar/GridTarget.lean, NPCompleteness-Lean4, commit
3e603e795b44fedcf7d6dd65b7d1e30547ead925 (Apache-2.0). Importing GridSat
also supplies the independently checked original Grid semantics. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGGridSource
open Complexity.SAT Complexity.Planar.Grid Complexity.Planar.Comb CPGBookSource

theorem grid_three (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    IsThreeCNF (gridCNF W m bits) := by
  intro c hc
  have two : ∀ {c : Clause}, (svars c).length = 2 → c.length ≤ 3 := by
    intro c h; rw [svars_length] at h; omega
  rw [gridCNF_eq] at hc
  simp only [List.mem_append] at hc
  have col : ∀ {j odd}, c ∈ column W j odd bits → c.length ≤ 3 := by
    intro j odd hc
    rcases mem_column hc with h | ⟨idx, _, t, ht, rfl⟩ | h
    · exact two (start_facts h).2.2
    · have := (cellT_shape _ _ t ht).2.1
      unfold inst; split <;> simp [this]
    · exact two (end_facts h).2.2
  rcases hc with ((hc | hc) | hc) | hc
  · obtain ⟨_, _, _, _, hc⟩ := mem_cols (Or.inl hc); exact col hc
  · obtain ⟨_, _, _, _, hc⟩ := mem_cols (Or.inr hc); exact col hc
  · obtain ⟨_, _, v, hv, hc⟩ := mem_rbsE.mp hc; exact two (rbEven_facts hv hc).2.2.1
  · obtain ⟨_, _, v, hv, hc⟩ := mem_rbsO.mp hc; exact two (rbOdd_facts hv hc).2.2.1

theorem formula (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    Formula (variableBound (gridCNF W m bits)) (gridCNF W m bits) where
  shape c hc := by
    obtain ⟨h2,hs⟩ := grid_clause_ok hc
    apply shape_of (by simpa only [svars_length] using h2) hs
    intro l hl
    exact literal_lt_variableBound hc hl
  three := grid_three W m bits

def book (W m : Nat) (bits : Nat → Nat → Bool × Bool) :=
  (formula W m bits).bookInput (grid_pairwise W m bits)

def gridScale (W m : Nat) (bits : Nat → Nat → Bool × Bool) : Int :=
  scale (variableBound (gridCNF W m bits)) (gridCNF W m bits).length

def normalized (W m : Nat) (bits : Nat → Nat → Bool × Bool) :=
  (book W m bits).normalized (gridScale W m bits)

theorem normalized_satisfiable_iff (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    (normalized W m bits).Satisfiable ↔
      ∃ a : Assignment, ∀ j, j < m → ∃ v, v < W ∧ litSat (bits j v).1 (bits j v).2 (a v) = true :=
  ((formula W m bits).normalized_formula_iff (grid_pairwise W m bits)).trans
    (grid_satisfiable_iff W m bits)

theorem normalized_normal_form (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    (normalized W m bits).NormalForm :=
  (formula W m bits).normalized_normal_form (grid_pairwise W m bits)

theorem incidence_checked (W m : Nat) (bits : Nat → Nat → Bool × Bool)
    (e : CPGBookOccurrenceLayout.Incidence (occurrenceCount (gridCNF W m bits))) :
    CPGCoordinateCertificate.pathCheck ((book W m bits).incidencePath (gridScale W m bits) e) = true :=
  (book W m bits).incidence_checked (Formula.scale_positive _ _)
    ((formula W m bits).book_levels (grid_pairwise W m bits)) e

theorem vertex_injective (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    Function.Injective ((book W m bits).vertexPoint (gridScale W m bits)) :=
  (book W m bits).vertexPoint_injective (Formula.scale_positive _ _)
    ((formula W m bits).book_levels (grid_pairwise W m bits))

#print axioms formula
#print axioms normalized_satisfiable_iff
#print axioms normalized_normal_form
#print axioms incidence_checked
#print axioms vertex_injective

end CPGGridSource
