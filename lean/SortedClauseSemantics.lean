import BookClauseSource

/-! Reorder the pinned source library's actual literals into increasing
spine order, retaining their signs and exact Boolean semantics. -/

set_option autoImplicit false

namespace CPGBookSource
open Complexity.SAT Complexity.Planar.Comb

def sortedLiterals (c : Complexity.SAT.Clause) : Complexity.SAT.Clause :=
  if sideOf c then c else c.reverse

theorem sorted_length (c : Complexity.SAT.Clause) : (sortedLiterals c).length = c.length := by
  unfold sortedLiterals
  split_ifs <;> simp

theorem sorted_mem (c : Complexity.SAT.Clause) (l : Literal) : l ∈ sortedLiterals c ↔ l ∈ c := by
  unfold sortedLiterals
  split_ifs <;> simp

theorem sorted_variables (c : Complexity.SAT.Clause) :
    (sortedLiterals c).map Literal.var = svars c := by
  unfold sortedLiterals svars
  split_ifs <;> simp

theorem sorted_eval (a : Assignment) (c : Complexity.SAT.Clause) :
    evalClause a (sortedLiterals c) = evalClause a c := by
  unfold sortedLiterals
  split_ifs <;> simp [evalClause]

theorem literal_true_iff (a : Assignment) (l : Literal) :
    evalLiteral a l = true ↔ a l.var = l.positive := by
  cases hp : l.positive <;> cases ha : a l.var <;> simp [evalLiteral,hp,ha]

theorem sorted_literal_bound {K : Nat} {c : Complexity.SAT.Clause} (hc : Shape K c)
    (k : Nat) (hk : k < (sortedLiterals c).length) : (sortedLiterals c)[k].var < K :=
  hc.2.1 _ ((sorted_mem c _).mp (List.getElem_mem hk))

theorem clause_true_iff (a : Assignment) (c : Complexity.SAT.Clause) :
    evalClause a c = true ↔ ∃ k : Nat, ∃ hk : k < (sortedLiterals c).length,
      a (sortedLiterals c)[k].var = (sortedLiterals c)[k].positive := by
  rw [← sorted_eval a c]
  simp only [evalClause,List.any_eq_true,literal_true_iff]
  constructor
  · rintro ⟨l,hl,ha⟩
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hl
    exact ⟨k,hk,he ▸ ha⟩
  · rintro ⟨k,hk,ha⟩
    exact ⟨_,List.getElem_mem hk,ha⟩

theorem formula_true_iff (a : Assignment) (f : CNF) :
    evalCNF a f = true ↔ ∀ j : Fin f.length,
      ∃ k : Nat, ∃ hk : k < (sortedLiterals f[j]).length,
        a (sortedLiterals f[j])[k].var = (sortedLiterals f[j])[k].positive := by
  simp only [evalCNF,List.all_eq_true,clause_true_iff]
  constructor
  · intro h j
    exact h _ (List.getElem_mem j.isLt)
  · intro h c hc
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
    have h' := h ⟨j,hj⟩
    change ∃ k : Nat, ∃ hk : k < (sortedLiterals f[j]).length,
      a (sortedLiterals f[j])[k].var = (sortedLiterals f[j])[k].positive at h'
    simpa only [he] using h'

#print axioms sorted_variables
#print axioms sorted_eval
#print axioms formula_true_iff

end CPGBookSource
