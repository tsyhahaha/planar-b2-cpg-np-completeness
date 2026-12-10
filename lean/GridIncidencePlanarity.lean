import GridVariableCoverage
import PlanarDeleteSuffix

/-! Delete all auxiliary variable-cycle edges from the actual pinned Grid
embedding. Each endpoint has an actual surviving literal incidence, including
zero-width columns. No satisfiability or connectivity premise is assumed. -/

set_option autoImplicit false

namespace CPGGridIncidencePlanarity
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid
open CPGGridVariableCoverage CPGPlanarDeleteSuffix

theorem occurrence_incident (f : CNF) (v : Nat)
    (h : ∃ c ∈ f, ∃ l ∈ c, l.var=v) : Incident (incidenceGraph f) (Sum.inl v) := by
  obtain ⟨c,hc,l,hl,hv⟩ := h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hl
  refine ⟨Sum.inr j,Or.inl ?_⟩
  rw [←hv]
  exact List.mem_of_getElem? (incidenceGraph_getElem? f j t hj ht)

theorem cycle_endpoints (f : CNF) (hk : 3 ≤ variableCount f)
    (hc : ∀ v, v < variableCount f → Incident (incidenceGraph f) (Sum.inl v))
    (e : Sum Nat Nat × Sum Nat Nat) (he : e ∈ variableCycle f) :
    e.1 ≠ e.2 ∧ Incident (incidenceGraph f) e.1 ∧ Incident (incidenceGraph f) e.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' : i < variableCount f := List.mem_range.mp hi
  have hp : 0 < variableCount f := by omega
  refine ⟨?_,hc i hi',hc _ (Nat.mod_lt _ hp)⟩
  intro h
  have h' := Sum.inl.inj h
  by_cases heq : i+1=variableCount f
  · rw [heq,Nat.mod_self] at h'
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i+1 < variableCount f)] at h'
    omega

theorem grid_incidence_planar (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    PlanarGraph (incidenceGraph (gridCNF W m bits)) := by
  by_cases hm : m=0
  · subst m
    simpa [gridCNF,incidenceGraph] using (planarGraph_nil : PlanarGraph ([] : List (Sum Nat Nat × Sum Nat Nat)))
  · apply CPGPlanarDeleteSuffix.planar_prefix _ (variableCycle (gridCNF W m bits))
    · exact cycle_endpoints _ (gridCNF_combOK (by omega : 1 ≤ m) bits).1
        (fun v hv => occurrence_incident _ v (actual_variable_covers W m bits v hv))
    · exact grid_cyclePlanar W m bits

#print axioms occurrence_incident
#print axioms cycle_endpoints
#print axioms grid_incidence_planar

end CPGGridIncidencePlanarity
