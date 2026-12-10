import SATCoreGraph
import CycleNormalization
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Direct, computable normalization into the actual SAT-core instance type.
This file preserves original clauses and adds one implication per occurrence.
The cyclic ordering's geometry and the machine-time bound are not asserted. -/

set_option autoImplicit false

namespace CPGSATNormalization

structure Input (nv nc no : Nat) where
  source : CPGCycleNormalization.Source (Fin nv) (Fin nc) (Fin no)
  slot : Fin no → Fin 3
  slots_injective : Function.Injective (fun o => (source.clause o,slot o))

namespace Input

variable {nv nc no : Nat} (S : Input nv nc no) (P : Equiv.Perm (Fin no))

def rawVar (r : Fin no × Fin 3) : Fin no := if r.2 = 2 then P r.1 else r.1
def rawClause (r : Fin no × Fin 3) : Fin nc ⊕ Fin no :=
  if r.2 = 0 then .inl (S.source.clause r.1) else .inr r.1
def rawPositive (r : Fin no × Fin 3) : Bool :=
  if r.2 = 0 then S.source.positive r.1 else decide (r.2 = 2)
def rawVariablePort (r : Fin no × Fin 3) : Fin 4 :=
  if r.2 = 0 then (if S.source.positive r.1 then 0 else 1)
  else if r.2 = 1 then (if S.source.positive r.1 then 1 else 3)
  else (if S.source.positive (P r.1) then 2 else 0)
def rawClausePort (r : Fin no × Fin 3) : Fin 3 :=
  if r.2 = 0 then S.slot r.1 else if r.2 = 1 then 0 else 1

theorem raw_sign (r : Fin no × Fin 3) :
    S.rawPositive r = decide ((S.rawVariablePort P r).val%2 = 0) := by
  rcases r with ⟨o,k⟩
  fin_cases k <;> simp [rawPositive,rawVariablePort]
  all_goals split_ifs <;> simp_all

theorem raw_variable_injective : Function.Injective (fun r => (rawVar P r,S.rawVariablePort P r)) := by
  rintro ⟨o,k⟩ ⟨p,l⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hv,hp⟩
  fin_cases k <;> fin_cases l
  all_goals simp only [rawVar,rawVariablePort] at hv hp
  all_goals norm_num at hv hp
  all_goals try { have he := P.injective hv; subst p; rfl }
  all_goals split_ifs at hp <;> simp_all

theorem raw_clause_injective : Function.Injective (fun r => (S.rawClause r,S.rawClausePort r)) := by
  rintro ⟨o,k⟩ ⟨p,l⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hc,hp⟩
  fin_cases k <;> fin_cases l <;> simp [rawClause,rawClausePort] at hc hp
  · have he := S.slots_injective (Prod.ext hc hp)
    subst p
    rfl
  · subst p; rfl
  · subst p; rfl

def normalized : CPGSATCore.Instance no (nc+no) (no*3) where
  var r := rawVar P (finProdFinEquiv.symm r)
  clause r := finSumFinEquiv (S.rawClause (finProdFinEquiv.symm r))
  variablePort r := S.rawVariablePort P (finProdFinEquiv.symm r)
  clausePort r := S.rawClausePort (finProdFinEquiv.symm r)
  positive r := S.rawPositive (finProdFinEquiv.symm r)
  sign_correct r := S.raw_sign P _
  variable_slots := by
    intro r s h
    exact finProdFinEquiv.symm.injective (S.raw_variable_injective P h)
  clause_slots := by
    intro r s h
    have hp := congrArg Prod.snd h
    have hc := finSumFinEquiv.injective (congrArg Prod.fst h)
    exact finProdFinEquiv.symm.injective (S.raw_clause_injective (Prod.ext hc hp))

theorem original_clause_iff (a : Fin no → Bool) (c : Fin nc) :
    (∃ r, S.rawClause r = Sum.inl c ∧ a (rawVar P r) = S.rawPositive r) ↔
      ∃ o, S.source.clause o = c ∧ a o = S.source.positive o := by
  constructor
  · rintro ⟨⟨o,k⟩,hc,ha⟩
    fin_cases k <;> simp [rawClause,rawVar,rawPositive] at hc ha
    exact ⟨o,hc,ha⟩
  · rintro ⟨o,hc,ha⟩
    exact ⟨(o,0),by simpa [rawClause] using hc,by simpa [rawVar,rawPositive] using ha⟩

theorem implication_clause_iff (a : Fin no → Bool) (o : Fin no) :
    (∃ r, S.rawClause r = Sum.inr o ∧ a (rawVar P r) = S.rawPositive r) ↔
      a o = false ∨ a (P o) = true := by
  constructor
  · rintro ⟨⟨p,k⟩,hc,ha⟩
    fin_cases k <;> simp [rawClause,rawVar,rawPositive] at hc ha
    · subst p; exact Or.inl ha
    · subst p; exact Or.inr ha
  · rintro (h|h)
    · exact ⟨(o,1),by simp [rawClause],by simpa [rawVar,rawPositive] using h⟩
    · exact ⟨(o,2),by simp [rawClause],by simpa [rawVar,rawPositive] using h⟩

theorem normalized_satisfiable_iff : (S.normalized P).Satisfiable ↔
    ∃ a : Fin no → Bool,
      (∀ c : Fin nc, ∃ o, S.source.clause o = c ∧ a o = S.source.positive o) ∧
      (∀ o, a o = false ∨ a (P o) = true) := by
  have representation : (S.normalized P).Satisfiable ↔
      ∃ a : Fin no → Bool, ∀ c : Fin nc ⊕ Fin no,
        ∃ r, S.rawClause r = c ∧ a (rawVar P r) = S.rawPositive r := by
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a,fun c => ?_⟩
      obtain ⟨r,hc,ha⟩ := h (finSumFinEquiv c)
      exact ⟨finProdFinEquiv.symm r,finSumFinEquiv.injective hc,ha⟩
    · rintro ⟨a,h⟩
      refine ⟨a,fun c => ?_⟩
      obtain ⟨r,hc,ha⟩ := h (finSumFinEquiv.symm c)
      refine ⟨finProdFinEquiv r,?_,?_⟩
      · change finSumFinEquiv (S.rawClause (finProdFinEquiv.symm (finProdFinEquiv r))) = c
        rw [Equiv.symm_apply_apply,hc,Equiv.apply_symm_apply]
      · change a (rawVar P (finProdFinEquiv.symm (finProdFinEquiv r))) =
          S.rawPositive (finProdFinEquiv.symm (finProdFinEquiv r))
        simpa using ha
  rw [representation]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun c => (S.original_clause_iff P a c).mp (h (.inl c)),
      fun o => (S.implication_clause_iff P a o).mp (h (.inr o))⟩
  · rintro ⟨a,hc,hi⟩
    refine ⟨a,fun c => ?_⟩
    cases c with
    | inl c => exact (S.original_clause_iff P a c).mpr (hc c)
    | inr o => exact (S.implication_clause_iff P a o).mpr (hi o)

def cycle (same : ∀ o, S.source.var (P o) = S.source.var o)
    (reaches : ∀ o p, S.source.var o = S.source.var p → ∃ n : Nat, P^[n] o = p) :
    S.source.OccurrenceCycle := ⟨P,same,reaches⟩

theorem source_satisfiable_iff
    (same : ∀ o, S.source.var (P o) = S.source.var o)
    (reaches : ∀ o p, S.source.var o = S.source.var p → ∃ n : Nat, P^[n] o = p) :
    (S.normalized P).Satisfiable ↔ S.source.Satisfiable := by
  have h : (S.normalized P).Satisfiable ↔ (S.cycle P same reaches).SplitSatisfiable :=
    S.normalized_satisfiable_iff P
  exact h.trans (CPGCycleNormalization.Source.OccurrenceCycle.satisfiable_iff
    S.source (S.cycle P same reaches))

#print axioms raw_sign
#print axioms raw_variable_injective
#print axioms raw_clause_injective
#print axioms normalized_satisfiable_iff
#print axioms source_satisfiable_iff

end Input
end CPGSATNormalization
