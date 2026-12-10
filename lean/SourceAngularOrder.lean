import CombAngularBridge

/-! The two actual occurrence orders agree up to reversal on each page at
each variable. This relates the original normalized layout to Comb.key; it
does not yet assert equality of entire node rotations after deleting spine
edges, nor planarity of a vertex-substituted graph. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookSource
open Complexity.Planar Complexity.SAT Complexity.Planar.Comb CPGBookCoordinates.Clause

theorem source_position_bounds {f : CNF} (j : Fin f.length)
    (hlen : f[j].length = 2 ∨ f[j].length = 3) :
    0 ≤ (sourceClause j.val f[j]).left ∧ (sourceClause j.val f[j]).right < (nK f : Int) := by
  have bound : ∀ v ∈ svars f[j], v < nK f := by
    intro v hv
    rw [← sorted_variables] at hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact (variableCount_spec f).1 _ (List.getElem_mem j.isLt) _ ((sorted_mem _ _).mp hl)
  rcases positions_cases (svars_size hlen) with ⟨a,b,hp⟩|⟨a,b,c,hp⟩ <;>
    simp_all [sourceClause,ofPositions]

namespace Formula
variable {K : Nat} {f : CNF}

theorem occurrence_key_top (F : Formula K f) (o : Fin (occurrenceCount f))
    (hs : sideOf f[(occurrenceParts f o).1] = true) :
    (key f (combOccurrence f o).val : Int) =
      (sourceClause (occurrenceParts f o).1.val f[(occurrenceParts f o).1]).angularKey
        (nK f) f.length (occurrenceParts f o).2 := by
  have hk : (occurrenceParts f o).2.val < f[(occurrenceParts f o).1].length := by
    simpa only [sorted_length] using occurrence_valid f o
  simpa only [combOccurrence,originalSlot,hs,ite_true] using
    key_at_top (occurrenceParts f o).1 (F.clause_size _) hs (occurrenceParts f o).2 hk

theorem occurrence_key_bottom (F : Formula K f) (o : Fin (occurrenceCount f))
    (hs : sideOf f[(occurrenceParts f o).1] = false) :
    (key f (combOccurrence f o).val : Int) =
      ((sourceClause (occurrenceParts f o).1.val f[(occurrenceParts f o).1]).reflected (nK f)).angularKey
        (nK f) f.length ((sourceClause (occurrenceParts f o).1.val f[(occurrenceParts f o).1]).reflectedSlot
          (occurrenceParts f o).2) := by
  have hk : (occurrenceParts f o).2.val < f[(occurrenceParts f o).1].length := by
    simpa only [sorted_length] using occurrence_valid f o
  exact key_at_bottom (occurrenceParts f o).1 (F.clause_size _) hs (occurrenceParts f o).2 hk

/-- The actual order used by occurrence normalization is the reverse of the
source key on a common page. Distinctness is unnecessary: equality is retained.
The scale, signs, clause indices and slot choice are those of bookInput. -/
theorem actual_key_order (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
    (a b : Fin (occurrenceCount f))
    (hvar : F.satInput.source.var a = F.satInput.source.var b)
    (hpage : sideOf f[(occurrenceParts f a).1] = sideOf f[(occurrenceParts f b).1]) :
    key f (combOccurrence f a).val < key f (combOccurrence f b).val ↔
      (if ((F.bookInput hlam).layout (scale K f.length)).lower b then
        -((F.bookInput hlam).layout (scale K f.length)).x b
       else ((F.bookInput hlam).layout (scale K f.length)).x b) <
      (if ((F.bookInput hlam).layout (scale K f.length)).lower a then
        -((F.bookInput hlam).layout (scale K f.length)).x a
       else ((F.bookInput hlam).layout (scale K f.length)).x a) := by
  let S := F.bookInput hlam
  have ab := source_position_bounds (occurrenceParts f a).1 (F.clause_size _)
  have bb := source_position_bounds (occurrenceParts f b).1 (F.clause_size _)
  have hp : (S.clause (S.sat.source.clause a)).slotPosition (S.sat.slot a) =
      (S.clause (S.sat.source.clause b)).slotPosition (S.sat.slot b) := by
    rw [S.position,S.position]
    exact congrArg (fun v : Fin K => (v.val : Int)) hvar
  have hbds := F.book_levels hlam
  have hc := S.valid (S.sat.source.clause a)
  have hd := S.valid (S.sat.source.clause b)
  have hi := S.slot_valid a
  have hj := S.slot_valid b
  have haM := hbds (S.sat.source.clause a)
  have hbM := hbds (S.sat.source.clause b)
  cases hs : sideOf f[(occurrenceParts f a).1]
  · have hs' : sideOf f[(occurrenceParts f b).1] = false := hpage.symm.trans hs
    have h := reflected_angularKey_order hc hd ab.1 bb.1 ab.2 bb.2 haM hbM
      (S.sat.slot a) (S.sat.slot b) hi hj hp
    dsimp only [S,bookInput,satInput] at h
    rw [← F.occurrence_key_bottom a hs,← F.occurrence_key_bottom b hs'] at h
    simp only [Int.ofNat_lt] at h
    simpa only [S,bookInput,CPGBookOccurrenceLayout.Input.layout,satInput,hs,hs',
      Bool.not_false,ite_true,neg_lt_neg_iff] using h
  · have hs' : sideOf f[(occurrenceParts f b).1] = true := hpage.symm.trans hs
    have h := angularKey_order hc hd ab.1 bb.1 ab.2 bb.2 haM hbM
      (S.sat.slot a) (S.sat.slot b) hi hj hp
    dsimp only [S,bookInput,satInput] at h
    rw [← F.occurrence_key_top a hs,← F.occurrence_key_top b hs'] at h
    simp only [Int.ofNat_lt] at h
    simpa only [S,bookInput,CPGBookOccurrenceLayout.Input.layout,satInput,hs,hs',
      Bool.not_true,Bool.false_eq_true,ite_false] using h

theorem actual_geometric_key_order (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
    (a b : Fin (occurrenceCount f))
    (hvar : F.satInput.source.var a = F.satInput.source.var b)
    (hpage : sideOf f[(occurrenceParts f a).1] = sideOf f[(occurrenceParts f b).1]) :
    CPGGeometricOccurrenceOrder.key
        ((F.bookInput hlam).layout (scale K f.length)).lower
        ((F.bookInput hlam).layout (scale K f.length)).x a <
      CPGGeometricOccurrenceOrder.key
        ((F.bookInput hlam).layout (scale K f.length)).lower
        ((F.bookInput hlam).layout (scale K f.length)).x b ↔
      key f (combOccurrence f b).val < key f (combOccurrence f a).val := by
  let S := F.bookInput hlam
  let L := S.layout (scale K f.length)
  have hp : L.lower a = L.lower b := by
    change Bool.not (sideOf f[(occurrenceParts f a).1]) = Bool.not (sideOf f[(occurrenceParts f b).1])
    exact congrArg Bool.not hpage
  have hd := S.layout_distinct (scale_positive K f.length) (F.book_levels hlam)
  have he : L.x a = L.x b → a = b := fun h => hd a b hvar hp h
  have ho := F.actual_key_order hlam b a hvar.symm hpage.symm
  change key f (combOccurrence f b).val < key f (combOccurrence f a).val ↔
    (if L.lower a then -L.x a else L.x a) < (if L.lower b then -L.x b else L.x b) at ho
  change CPGGeometricOccurrenceOrder.key L.lower L.x a <
    CPGGeometricOccurrenceOrder.key L.lower L.x b ↔ _
  rw [ho]
  cases ha : L.lower a
  · have hb := hp.symm.trans ha
    rw [CPGGeometricOccurrenceOrder.upper_lt ha hb]
    simp only [hb,Bool.false_eq_true,ite_false]
    constructor
    · rintro (h|⟨h,hlt⟩)
      · exact h
      · exact False.elim ((ne_of_lt hlt) (he h))
    · exact Or.inl
  · have hb := hp.symm.trans ha
    rw [CPGGeometricOccurrenceOrder.lower_lt ha hb]
    simp only [hb,ite_true,neg_lt_neg_iff]
    constructor
    · rintro (h|⟨h,hlt⟩)
      · exact h
      · exact False.elim ((ne_of_lt hlt) (he h))
    · exact Or.inl

#print axioms occurrence_key_top
#print axioms occurrence_key_bottom
#print axioms actual_key_order
#print axioms actual_geometric_key_order

end Formula
end CPGBookSource
