import SourceAngularOrder
import Complexity.Planar.CombDarts

/-! Pull the actual pinned Comb occurrence lists back through the established
occurrence bijection. These lists preserve the source order and literal signs.
The two spine darts can then be filtered from the actual source rotation.
-/

set_option autoImplicit false

namespace CPGBookSource.Formula
open Complexity.SAT Complexity.Planar Complexity.Planar.Comb

variable {K : Nat} {f : CNF} (F : Formula K f)

noncomputable def sourceGroup (s : Bool) (v : Nat) : List (Fin (occurrenceCount f)) :=
  (group f s v).attach.map fun e =>
    F.combOccurrenceEquiv.symm ⟨e.val,(mem_group.mp e.property).1⟩

theorem sourceGroup_map (s : Bool) (v : Nat) :
    (F.sourceGroup s v).map (fun o => (combOccurrence f o).val) = group f s v := by
  unfold sourceGroup
  rw [List.map_map]
  simpa only [Function.comp_def,show combOccurrence f = F.combOccurrenceEquiv by rfl,
    Equiv.apply_symm_apply] using (List.attach_map_subtype_val (group f s v))

theorem mem_sourceGroup (s : Bool) (v : Nat) (o : Fin (occurrenceCount f)) :
    o ∈ F.sourceGroup s v ↔ At f s v (combOccurrence f o).val := by
  have hm : (combOccurrence f o).val ∈ (F.sourceGroup s v).map (fun o => (combOccurrence f o).val) ↔
      o ∈ F.sourceGroup s v := by
    constructor
    · rintro h
      obtain ⟨p,hp,he⟩ := List.mem_map.mp h
      have hpo : p=o := combOccurrence_injective f (Fin.ext he)
      simpa only [hpo] using hp
    · exact fun h => List.mem_map.mpr ⟨o,h,rfl⟩
  rw [sourceGroup_map,mem_group] at hm
  exact hm.symm

theorem literal_nK_bound (o : Fin (occurrenceCount f)) : (occurrenceLiteral f o).var < nK f :=
  (variableCount_spec f).1 _ (List.getElem_mem (occurrenceParts f o).1.isLt) _
    (occurrenceLiteral_mem f o)

theorem mem_sourceGroup_at (s : Bool) (v : Nat) (hv : v < nK f) (o : Fin (occurrenceCount f)) :
    o ∈ F.sourceGroup s (opos f s v) ↔
      sideOf f[(occurrenceParts f o).1] = s ∧ (occurrenceLiteral f o).var = v := by
  rw [mem_sourceGroup]
  simp only [At,(combOccurrence f o).isLt,true_and,combOccurrence_side,ov,combOccurrence_variable]
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨hs,?_⟩
    rw [hs] at he
    exact opos_inj (literal_nK_bound o) hv he
  · rintro ⟨hs,hv⟩
    refine ⟨hs,?_⟩
    rw [hs,hv]

noncomputable def sourceRotation (v : Nat) : List (Fin (occurrenceCount f)) :=
  F.sourceGroup true v ++ F.sourceGroup false (nK f-1-v)

theorem mem_sourceRotation (v : Nat) (hv : v < nK f) (o : Fin (occurrenceCount f)) :
    o ∈ F.sourceRotation v ↔ (occurrenceLiteral f o).var = v := by
  have ht := F.mem_sourceGroup_at true v hv o
  have hb := F.mem_sourceGroup_at false v hv o
  simp only [opos,Bool.false_eq_true,ite_false,ite_true] at ht hb
  simp only [sourceRotation,List.mem_append,ht,hb]
  cases sideOf f[(occurrenceParts f o).1] <;> simp

theorem sourceRotation_map (v : Nat) :
    (F.sourceRotation v).map (fun o => 2*(combOccurrence f o).val) =
      legs f true v ++ legs f false (nK f-1-v) := by
  simp only [sourceRotation,List.map_append,legs]
  have ht := congrArg (List.map (2*·)) (F.sourceGroup_map true v)
  have hb := congrArg (List.map (2*·)) (F.sourceGroup_map false (nK f-1-v))
  simpa only [List.map_map,Function.comp_def] using congrArg₂ (fun x y => x ++ y) ht hb

theorem sourceRotation_eq_filtered (v : Nat) :
    (F.sourceRotation v).map (fun o => 2*(combOccurrence f o).val) =
      (rot f v).filter (fun d => decide (d < 2*nM f)) := by
  rw [sourceRotation_map]
  have hl (s : Bool) (w : Nat) :
      (legs f s w).filter (fun d => decide (d < 2*nM f)) = legs f s w := by
    apply List.filter_eq_self.mpr
    intro d hd
    obtain ⟨e,he,rfl⟩ := legs_mem.mp hd
    simpa only [decide_eq_true_eq] using (show 2*e < 2*nM f by have := he.1; omega)
  have he : ¬spE f v < 2*nM f := by unfold spE; omega
  have hw : ¬spW f v < 2*nM f := by unfold spW; omega
  simp [rot,List.filter_append,he,hw,hl]

#print axioms sourceGroup_map
#print axioms mem_sourceGroup_at
#print axioms mem_sourceRotation
#print axioms sourceRotation_eq_filtered

end CPGBookSource.Formula
