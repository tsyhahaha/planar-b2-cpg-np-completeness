import BookFormulaOccurrences
import BookOccurrenceLayout

/-! Instantiate the geometric book-input record from the actual source CNF,
its clause-shape and pairwise-laminarity predicates. Literal signs, reversed
bottom-page order, and every legitimate slot are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookSource
open Complexity.SAT Complexity.Planar.Comb

theorem positions_slot_allowed {p : List Nat} (hp : p.length = 2 ∨ p.length = 3)
    (j : Nat) (k : Fin 3) : (ofPositions j p).slotAllowed k ↔ k.val < p.length := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;>
    fin_cases k <;> simp [ofPositions,CPGBookCoordinates.Clause.slotAllowed]

theorem positions_slot_position {p : List Nat} (hp : p.length = 2 ∨ p.length = 3)
    (j : Nat) (k : Fin 3) (hk : k.val < p.length) :
    (ofPositions j p).slotPosition k = (p[k.val] : Int) := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;> fin_cases k
  all_goals simp_all [ofPositions,CPGBookCoordinates.Clause.slotPosition] <;> norm_num at hk

theorem source_slot_allowed {c : Complexity.SAT.Clause} (hc : c.length = 2 ∨ c.length = 3)
    (j : Nat) (k : Fin 3) : (sourceClause j c).slotAllowed k ↔ k.val < c.length := by
  exact (positions_slot_allowed (svars_size hc) j k).trans (by rw [svars_length])

theorem source_slot_position {c : Complexity.SAT.Clause} (hc : c.length = 2 ∨ c.length = 3)
    (j : Nat) (k : Fin 3) (hk : k.val < (sortedLiterals c).length) :
    (sourceClause j c).slotPosition k = ((sortedLiterals c)[k.val].var : Int) := by
  have hp : k.val < (svars c).length := by simpa only [svars_length,sorted_length] using hk
  have h := positions_slot_position (svars_size hc) j k hp
  change (sourceClause j c).slotPosition k = ((svars c)[k.val] : Int) at h
  simpa only [← sorted_variables,List.getElem_map] using h

theorem lamRaw_symm {p q : List Nat} (h : LamRaw p q) : LamRaw q p := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem indexed_laminar {f : CNF}
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
    (i j : Fin f.length) (hne : i ≠ j) (hp : sideOf f[i] = sideOf f[j]) :
    LamRaw (svars f[i]) (svars f[j]) := by
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne' with h|h
  · exact List.pairwise_iff_getElem.mp hlam i.val j.val i.isLt j.isLt h hp
  · exact lamRaw_symm (List.pairwise_iff_getElem.mp hlam j.val i.val j.isLt i.isLt h hp.symm)

namespace Formula
variable {K : Nat} {f : CNF}

theorem clause_size (F : Formula K f) (j : Fin f.length) : f[j].length = 2 ∨ f[j].length = 3 := by
  change f[j.val].length = 2 ∨ f[j.val].length = 3
  have h2 := (F.shape _ (List.getElem_mem j.isLt)).1
  have h3 := F.three _ (List.getElem_mem j.isLt)
  omega

def bookInput (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d)) :
    CPGBookOccurrenceLayout.Input K f.length (occurrenceCount f) where
  sat := F.satInput
  clause j := sourceClause j.val f[j]
  lower j := !(sideOf f[j])
  valid j := source_valid (F.shape _ (List.getElem_mem j.isLt)) (F.clause_size j) j.isLt
  index j := ofPositions_index (svars_size (F.clause_size j)) j.val
  slot_valid o := (source_slot_allowed (F.clause_size (occurrenceParts f o).1) _ _).mpr
    (by simpa only [sorted_length,satInput] using occurrence_valid f o)
  position o := source_slot_position (F.clause_size (occurrenceParts f o).1) _ _ (occurrence_valid f o)
  laminar i j hne hp := by
    apply ofPositions_laminar (svars_size (F.clause_size i)) (svars_size (F.clause_size j))
    apply indexed_laminar hlam i j hne
    cases hi : sideOf f[i] <;> cases hj : sideOf f[j] <;> simp_all

theorem book_levels (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
    (j : Fin f.length) : ((F.bookInput hlam).clause j).level f.length < scale K f.length :=
  (source_level_bounds (F.shape _ (List.getElem_mem j.isLt)) (F.clause_size j) j.isLt).2

theorem scale_positive (K m : Nat) : 0 < scale K m := by unfold scale; positivity

theorem book_port_coverage (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
    (j : Fin f.length) (k : Fin 3) (hk : ((F.bookInput hlam).clause j).slotAllowed k) :
    ∃ o, (F.bookInput hlam).sat.source.clause o = j ∧ (F.bookInput hlam).sat.slot o = k :=
  F.slot_coverage j k ((source_slot_allowed (F.clause_size j) j.val k).mp hk)

theorem normalized_formula_iff (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d)) :
    ((F.bookInput hlam).normalized (scale K f.length)).Satisfiable ↔ Complexity.SAT.Satisfiable f :=
  ((F.bookInput hlam).normalized_satisfiable_iff (scale K f.length)).trans F.satisfiable_iff

#print axioms bookInput
#print axioms book_levels
#print axioms book_port_coverage
#print axioms normalized_formula_iff

end Formula
end CPGBookSource
