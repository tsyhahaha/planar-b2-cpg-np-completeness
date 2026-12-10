import NormalizedIncidenceRotation
import MapCountCover

/-! Node counts for the explicit occurrence expansion. Source variable cycles
are replaced by one copy vertex and one implication vertex per occurrence;
the clause cycles are retained. -/

set_option autoImplicit false

namespace CPGNormalizedIncidenceNodeCounts
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGNormalizedIncidenceRotation CPGMapCountCover

variable {n : Nat} (P C : Equiv.Perm (Fin n))
local notation "G" => sourceMap P C
local notation "H" => expandedMap P C

theorem cmin_root (Q : Equiv.Perm (Fin n)) (o : Fin n) :
    cmin Q o ∈ (List.finRange n).filter (CycleMin Q) := by
  have he : cmin Q (cmin Q o)=cmin Q o := by
    obtain ⟨k,_,hk⟩ := cmin_mem (p:=Q) o
    exact (congrArg (cmin Q) hk.symm).trans (cmin_iterate Q.injective o k)
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(cmin_eq_iff Q.injective _).mp he⟩

theorem source_variable_step (o : Fin n) : Orbit (G).node (dart o 0) (dart (P o) 0) := by
  apply orbit_symm (hm_node_inj G)
  exact ⟨1,by simp [iterate,sourceMap,sourceNode,lift,dart]⟩

theorem source_nodes_le : cycleCount (G).node ≤ cycleCount P+cycleCount C := by
  let xs := ((List.finRange n).filter (CycleMin P)).map (fun o => dart o (0:Fin 2)) ++
    ((List.finRange n).filter (CycleMin C)).map (fun o => dart o (1:Fin 2))
  have hc : ∀ d, ∃ e ∈ xs, Orbit (G).node d e := by
    intro d
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
    fin_cases s
    · refine ⟨dart (cmin P o) 0,List.mem_append_left _
        (List.mem_map.mpr ⟨_,cmin_root P o,rfl⟩),?_⟩
      obtain ⟨k,_,hk⟩ := cmin_mem (p:=P) o
      exact orbit_simulation P (G).node (fun x => dart x 0) (source_variable_step P C) ⟨k,hk⟩
    · refine ⟨dart (cmin C o) 1,List.mem_append_right _
        (List.mem_map.mpr ⟨_,cmin_root C o,rfl⟩),?_⟩
      obtain ⟨k,_,hk⟩ := cmin_mem (p:=C) o
      apply orbit_simulation C (G).node (fun x => dart x 1) _ ⟨k,hk⟩
      intro x
      exact ⟨1,by simp [iterate,sourceMap,sourceNode,lift,dart]⟩
  have hb := cycles_le_cover (G).node (hm_node_inj G) xs hc
  simpa only [xs,List.length_append,List.length_map,←List.countP_eq_length_filter,cycleCount_eq] using hb

noncomputable def nodeLabel (d : Fin (n*6)) : Fin n ⊕ (Fin n ⊕ Fin n) :=
  let r := finProdFinEquiv.symm d
  ![Sum.inr (Sum.inl r.1),Sum.inl (cmin C r.1),Sum.inr (Sum.inl r.1),
    Sum.inr (Sum.inr r.1),Sum.inr (Sum.inr r.1),Sum.inr (Sum.inl (P r.1))] r.2

theorem nodeLabel_step (d : Fin (n*6)) : nodeLabel P C ((H).node d)=nodeLabel P C d := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  fin_cases s <;> simp [nodeLabel,expandedMap,expandedNode,lift,cmin_step C.injective]

theorem expanded_nodes_ge : 2*n+cycleCount C ≤ cycleCount (H).node := by
  let extra := (List.finRange n).map (fun o => dart o (0:Fin 6)) ++
    (List.finRange n).map (fun o => dart o (3:Fin 6))
  have he : (extra.map (nodeLabel P C))=
      (List.finRange n).map (fun o => Sum.inr (Sum.inl o)) ++
      (List.finRange n).map (fun o => Sum.inr (Sum.inr o)) := by
    simp [extra,List.map_map,Function.comp_def,nodeLabel,dart]
  have hd : (extra.map (nodeLabel P C)).Nodup := by
    rw [he,List.nodup_append]
    refine ⟨(List.nodup_finRange n).map (Sum.inr_injective.comp Sum.inl_injective),
      (List.nodup_finRange n).map (Sum.inr_injective.comp Sum.inr_injective),?_⟩
    intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    cases h
  have hn : ∀ d ∈ extra, ∃ x, nodeLabel P C d=Sum.inr x := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd <;>
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp hd
    · exact ⟨Sum.inl o,by simp [nodeLabel,dart]⟩
    · exact ⟨Sum.inr o,by simp [nodeLabel,dart]⟩
  have hb := cycleCount_extend_ge C C.injective (H).node (fun o => dart o 1)
    (nodeLabel P C) (nodeLabel_step P C) (by intro o; simp [nodeLabel,dart]) extra hd hn
  simp only [extra,List.length_append,List.length_map,List.length_finRange] at hb
  omega

#print axioms source_nodes_le
#print axioms nodeLabel_step
#print axioms expanded_nodes_ge

end CPGNormalizedIncidenceNodeCounts
