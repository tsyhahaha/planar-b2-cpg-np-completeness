import GridIncidencePlanarity
import OrderedSuffixDeletion

/-! The actual pinned Grid embedding after spine deletion retains the exact
first-return relation to Comb.nxt, including empty and zero-width inputs. -/

set_option autoImplicit false

namespace CPGGridOrderedEmbedding
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb Complexity.Planar.Grid
open CPGOrderedPlanarity CPGGridIncidencePlanarity CPGGridVariableCoverage

theorem comb_ordered {f : CNF} (hc : CombOK f) :
    Ordered (incidenceGraph f ++ variableCycle f) (nxt f) := by
  apply of_pointwise _ (nxt f) (hmap hc) (fun d => rfl) ?_ ?_ (fun _ => rfl)
  · intro d d'
    rw [end_eq hc (dart_lt hc d),end_eq hc (dart_lt hc d')]
    constructor
    · rintro ⟨k,hk⟩
      have he := (iterate_end hc (dart_lt hc d) k).2
      rw [←iterate_val hc,hk] at he
      rw [he]
    · intro he
      simp only [Option.some.injEq] at he
      obtain ⟨k,hk⟩ := reach_of_end hc (dart_lt hc d) (dart_lt hc d') he
      exact ⟨k,Fin.ext (by rw [iterate_val hc]; exact hk)⟩
  · apply planar_of_bounds _ (nM f+nK f) (nK f+f.length) (nM f-f.length+1) 1
    · have he := cycleCount_graphEdge_ge (E:=(incidenceGraph f ++ variableCycle f).length)
        (edge:=(hmap hc).edge) (fun d => rfl)
      have hl := es_length (f:=f)
      omega
    · exact nodes_ge hc
    · exact faces_ge hc
    · exact components_le hc
    · have hm := m_le_M hc
      have hl := es_length (f:=f)
      omega

theorem grid_ordered (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    Ordered (incidenceGraph (gridCNF W m bits)) (nxt (gridCNF W m bits)) := by
  by_cases hm : m=0
  · subst m
    simpa [gridCNF,incidenceGraph] using
      (CPGOrderedPlanarity.nil (V:=Sum Nat Nat) (nxt (gridCNF W 0 bits)))
  · apply CPGOrderedSuffixDeletion.ordered_prefix _ (variableCycle (gridCNF W m bits)) _
    · exact cycle_endpoints _ (gridCNF_combOK (by omega : 1 ≤ m) bits).1
        (fun v hv => occurrence_incident _ v (actual_variable_covers W m bits v hv))
    · exact comb_ordered (gridCNF_combOK (by omega : 1 ≤ m) bits)

#print axioms comb_ordered
#print axioms grid_ordered

end CPGGridOrderedEmbedding
