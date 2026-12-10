import BookFormulaBridge

/-! Counts for the actual source formula, including empty formulas. These
establish the existing normal-form contract without assuming a port count. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookSource
open Complexity.SAT Complexity.Planar.Comb

theorem occurrence_count_bound (f : CNF) : occurrenceCount f ≤ 3*f.length := by
  have h := Fintype.card_subtype_le
    (fun r : Fin (f.length*3) => (rawParts f r).2.val < (sortedLiterals f[(rawParts f r).1]).length)
  simpa only [occurrenceCount,Fintype.card_fin,Nat.mul_comm] using h

namespace Formula
variable {K : Nat} {f : CNF}

def clauseOccurrence (F : Formula K f) (j : Fin f.length) (k : Fin f[j].length) :
    Fin (occurrenceCount f) :=
  occurrenceAt f j ⟨k.val,lt_of_lt_of_le k.isLt (F.three _ (List.getElem_mem j.isLt))⟩
    (by simpa only [sorted_length] using k.isLt)

theorem clauseOccurrence_clause (F : Formula K f) (j : Fin f.length) (k : Fin f[j].length) :
    F.satInput.source.clause (F.clauseOccurrence j k) = j :=
  congrArg Prod.fst (occurrenceAt_parts f j _ _)

theorem clauseOccurrence_slot (F : Formula K f) (j : Fin f.length) (k : Fin f[j].length) :
    (F.satInput.slot (F.clauseOccurrence j k)).val = k.val :=
  congrArg (fun p => (Prod.snd p).val) (occurrenceAt_parts f j _ _)

theorem clause_occurrence_count (F : Formula K f) (j : Fin f.length) :
    (Finset.univ.filter (fun o => F.satInput.source.clause o = j)).card = f[j].length := by
  have h := Finset.card_bij (s := Finset.univ (α := Fin f[j].length))
    (t := Finset.univ.filter (fun o => F.satInput.source.clause o = j))
    (fun k _ => F.clauseOccurrence j k) (by
      intro k _
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using F.clauseOccurrence_clause j k)
    (by
      intro k _ l _ he
      apply Fin.ext
      have h := congrArg (fun o => (F.satInput.slot o).val) he
      simpa only [F.clauseOccurrence_slot] using h)
    (by
      intro o ho
      have hj : (occurrenceParts f o).1 = j := by
        exact (Finset.mem_filter.mp ho).2
      have hk : (occurrenceParts f o).2.val < f[j].length := by
        simpa only [sorted_length,hj] using occurrence_valid f o
      let k : Fin f[j].length := ⟨(occurrenceParts f o).2.val,hk⟩
      refine ⟨k,Finset.mem_univ _,?_⟩
      apply occurrenceParts_injective f
      apply Prod.ext
      · exact (F.clauseOccurrence_clause j k).trans hj.symm
      · apply Fin.ext
        exact F.clauseOccurrence_slot j k)
  simpa only [Finset.card_univ,Fintype.card_fin] using h.symm

theorem normalized_normal_form (F : Formula K f)
    (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d)) :
    ((F.bookInput hlam).normalized (scale K f.length)).NormalForm := by
  apply F.satInput.normal_form
  intro j
  rw [F.clause_occurrence_count j]
  exact F.clause_size j

#print axioms clause_occurrence_count
#print axioms normalized_normal_form

end Formula

#print axioms occurrence_count_bound

end CPGBookSource
