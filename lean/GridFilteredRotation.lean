import GridOrderedEmbedding
import FilteredCycleFirstReturn

/-! The surviving variable rotation of the actual erased Grid embedding is
exactly the pinned source rotation with its auxiliary spine darts filtered out. -/

set_option autoImplicit false

namespace CPGGridFilteredRotation
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb Complexity.Planar.Grid
open CPGFirstReturn CPGOrderedPlanarity CPGGridOrderedEmbedding

theorem incidence_length (f : CNF) : (incidenceGraph f).length=nM f := incidenceGraph_length f

theorem filtered_first {f : CNF} (hc : CombOK f) (v x : Nat) (hv : v < nK f)
    (hx : x ∈ rot f v) (hk : x < 2*nM f) :
    First (nxt f) (fun z => decide (z < 2*nM f)=true) x
      (rnext ((rot f v).filter (fun d => decide (d < 2*nM f))) x) := by
  obtain ⟨k,hk',he,ha⟩ := CPGFilteredCycle.first_filter (rot f v)
    (fun d => decide (d < 2*nM f)) (rot_nodup hc) x hx (by simpa)
  refine ⟨k,hk',?_,?_⟩
  · rw [iterate_rot hc hv hx]
    exact he
  · intro t ht ht'
    rw [iterate_rot hc hv hx]
    exact ha t ht ht'

theorem node_eq_filtered {f : CNF} (hc : CombOK f)
    (G : Hypermap (2*(incidenceGraph f).length)) (ho : Induces (nxt f) G.node Fin.val)
    (v : Nat) (hv : v < nK f) (d : Fin (2*(incidenceGraph f).length)) (hd : d.val ∈ rot f v) :
    (G.node d).val=rnext ((rot f v).filter (fun x => decide (x < 2*nM f))) d.val := by
  have he : (Set.range (Fin.val : Fin (2*(incidenceGraph f).length) → Nat) : Nat → Prop)=
      (fun z => decide (z < 2*nM f)=true) := by
    funext z
    apply propext
    constructor
    · rintro ⟨a,rfl⟩
      simpa only [decide_eq_true_eq,←incidence_length f] using a.isLt
    · intro hz
      have hz' : z < 2*(incidenceGraph f).length := by
        simpa only [decide_eq_true_eq,←incidence_length f] using hz
      exact ⟨⟨z,hz'⟩,rfl⟩
  have ho' := ho d
  rw [he] at ho'
  have hd' : d.val < 2*nM f := by simpa only [incidence_length f] using d.isLt
  have hf := filtered_first hc v d.val hv hd hd'
  have hk : decide ((G.node d).val < 2*nM f)=true := by
    simpa only [decide_eq_true_eq,←incidence_length f] using (G.node d).isLt
  have hr := rnext_mem ((rot_nodup hc (v:=v)).filter (fun x => decide (x < 2*nM f)))
    (List.mem_filter.mpr ⟨hd,by simpa using hd'⟩)
  exact unique hk (List.mem_filter.mp hr).2 ho' hf

theorem grid_embedding (W m : Nat) (bits : Nat → Nat → Bool × Bool) :
    ∃ G : Hypermap (2*(incidenceGraph (gridCNF W m bits)).length),
      IsGraphEdge G.edge ∧
      (∀ x y, CPGPlanarNodeOrbits.Orbit G.node x y ↔
        halfEdgeEnd (incidenceGraph (gridCNF W m bits)) x.val=
          halfEdgeEnd (incidenceGraph (gridCNF W m bits)) y.val) ∧
      G.Planar ∧ Induces (nxt (gridCNF W m bits)) G.node Fin.val ∧
      ∀ v, v < nK (gridCNF W m bits) → ∀ d,
        d.val ∈ rot (gridCNF W m bits) v →
        (G.node d).val=rnext ((rot (gridCNF W m bits) v).filter
          (fun x => decide (x < 2*nM (gridCNF W m bits)))) d.val := by
  obtain ⟨G,hp,hn,hg,ho⟩ := grid_ordered W m bits
  refine ⟨G,hp,hn,hg,ho,?_⟩
  intro v hv d hd
  by_cases hm : m=0
  · subst m
    simp [gridCNF,nK,variableCount] at hv
  · exact node_eq_filtered (gridCNF_combOK (by omega : 1 ≤ m) bits) G ho v hv d hd

#print axioms filtered_first
#print axioms node_eq_filtered
#print axioms grid_embedding

end CPGGridFilteredRotation
