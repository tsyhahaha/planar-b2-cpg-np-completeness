import SATNormalization
import Mathlib.Data.Finset.Card

/-! The actual normalization has three occurrences per copied variable and
preserves old clause lengths while adding two-literal implication clauses. -/

set_option autoImplicit false

namespace CPGSATNormalization.Input

variable {nv nc no : Nat} (S : Input nv nc no) (P : Equiv.Perm (Fin no))

theorem raw_variable_count (v : Fin no) :
    (Finset.univ.filter (fun r : Fin no × Fin 3 => rawVar P r = v)).card = 3 := by
  let f : Fin 3 → Fin no × Fin 3 := fun k => (if k = 2 then P.symm v else v,k)
  have h := Finset.card_bij (s := Finset.univ) (t := Finset.univ.filter
      (fun r : Fin no × Fin 3 => rawVar P r = v)) (fun k _ => f k) (by
        intro k _
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        fin_cases k <;> simp [f,rawVar]) (by
        intro k _ l _ h
        exact congrArg Prod.snd h) (by
        rintro ⟨o,k⟩ hr
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr
        refine ⟨k,Finset.mem_univ _,?_⟩
        apply Prod.ext
        · fin_cases k <;> simp [rawVar] at hr <;> simp [f]
          · exact hr.symm
          · exact hr.symm
          · exact P.symm_apply_eq.mpr hr.symm
        · rfl)
  simpa using h.symm

theorem variable_count (v : Fin no) :
    (Finset.univ.filter (fun r => (S.normalized P).var r = v)).card = 3 := by
  have h := Finset.card_equiv (s := Finset.univ.filter (fun r => (S.normalized P).var r = v))
    (t := Finset.univ.filter (fun r : Fin no × Fin 3 => rawVar P r = v))
    finProdFinEquiv.symm (by intro r; simp [normalized])
  exact h.trans (raw_variable_count P v)

theorem raw_original_count (c : Fin nc) :
    (Finset.univ.filter (fun r : Fin no × Fin 3 => S.rawClause r = Sum.inl c)).card =
      (Finset.univ.filter (fun o => S.source.clause o = c)).card := by
  symm
  apply Finset.card_bij (fun o _ => (o,0))
  · intro o ho
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ho ⊢
    simpa [rawClause] using ho
  · intro o _ p _ h
    exact congrArg Prod.fst h
  · rintro ⟨o,k⟩ hr
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr
    fin_cases k <;> simp [rawClause] at hr
    exact ⟨o,by simpa using hr,rfl⟩

theorem raw_implication_count (o : Fin no) :
    (Finset.univ.filter (fun r : Fin no × Fin 3 => S.rawClause r = Sum.inr o)).card = 2 := by
  have h : Finset.univ.filter (fun r : Fin no × Fin 3 => S.rawClause r = Sum.inr o) =
      {(o,1),(o,2)} := by
    ext r
    rcases r with ⟨p,k⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    fin_cases k <;> simp [rawClause]
  rw [h]
  simp

theorem clause_count (c : Fin nc ⊕ Fin no) :
    (Finset.univ.filter (fun r => (S.normalized P).clause r = finSumFinEquiv c)).card =
      (Finset.univ.filter (fun r : Fin no × Fin 3 => S.rawClause r = c)).card := by
  apply Finset.card_equiv finProdFinEquiv.symm
  intro r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact finSumFinEquiv.injective.eq_iff

theorem normal_form
    (h : ∀ c : Fin nc, (Finset.univ.filter (fun o => S.source.clause o = c)).card = 2 ∨
      (Finset.univ.filter (fun o => S.source.clause o = c)).card = 3) :
    (S.normalized P).NormalForm := by
  refine ⟨S.variable_count P,fun c => ?_⟩
  obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective c
  rw [S.clause_count P c]
  cases c with
  | inl c => simpa [S.raw_original_count c] using h c
  | inr o => exact Or.inl (S.raw_implication_count o)

#print axioms variable_count
#print axioms clause_count
#print axioms normal_form

end CPGSATNormalization.Input
