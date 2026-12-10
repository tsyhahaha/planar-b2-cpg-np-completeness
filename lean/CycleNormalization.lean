import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

/-! Exact satisfiability equivalence for splitting occurrences and adding
cyclic implications. The occurrence successor's reachability contract is
explicit; no planar drawing or computability conclusion is asserted here. -/

set_option autoImplicit false

namespace CPGCycleNormalization

structure Source (V C O : Type) where
  var : O → V
  clause : O → C
  positive : O → Bool

namespace Source

variable {V C O : Type} (S : Source V C O)

def Satisfiable : Prop := ∃ a : V → Bool, ∀ c : C,
  ∃ o : O, S.clause o = c ∧ a (S.var o) = S.positive o

structure OccurrenceCycle where
  next : O → O
  same_variable : ∀ o, S.var (next o) = S.var o
  reaches : ∀ o p, S.var o = S.var p → ∃ n : Nat, next^[n] o = p

namespace OccurrenceCycle

variable (T : S.OccurrenceCycle)

def SplitSatisfiable : Prop := ∃ a : O → Bool,
  (∀ c : C, ∃ o : O, S.clause o = c ∧ a o = S.positive o) ∧
  (∀ o : O, a o = false ∨ a (T.next o) = true)

theorem true_propagates (a : O → Bool)
    (h : ∀ o, a o = false ∨ a (T.next o) = true)
    (o : O) (ho : a o = true) (n : Nat) : a (T.next^[n] o) = true := by
  induction n with
  | zero => simpa using ho
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases h (T.next^[n] o) with hf | ht
      · simp_all
      · exact ht

theorem copies_agree (a : O → Bool)
    (h : ∀ o, a o = false ∨ a (T.next o) = true)
    (o p : O) (hv : S.var o = S.var p) : a o = a p := by
  obtain ⟨n,hn⟩ := T.reaches o p hv
  obtain ⟨m,hm⟩ := T.reaches p o hv.symm
  cases ho : a o <;> cases hp : a p
  · rfl
  · have ht := true_propagates S T a h p hp m
    rw [hm,ho] at ht
    contradiction
  · have ht := true_propagates S T a h o ho n
    rw [hn,hp] at ht
    contradiction
  · rfl

theorem satisfiable_iff : T.SplitSatisfiable ↔ S.Satisfiable := by
  constructor
  · rintro ⟨a,hclauses,hcycle⟩
    classical
    let b : V → Bool := fun v => decide (∃ o, S.var o = v ∧ a o = true)
    have agree : ∀ o, b (S.var o) = a o := by
      intro o
      cases ho : a o
      · have hn : ¬ ∃ p, S.var p = S.var o ∧ a p = true := by
          rintro ⟨p,hp,ht⟩
          have he := copies_agree S T a hcycle p o hp
          rw [ht,ho] at he
          contradiction
        simp [b,hn]
      · simp only [b,decide_eq_true_eq]
        exact ⟨o,rfl,ho⟩
    refine ⟨b,fun c => ?_⟩
    obtain ⟨o,hc,ha⟩ := hclauses c
    exact ⟨o,hc,(agree o).trans ha⟩
  · rintro ⟨a,h⟩
    refine ⟨fun o => a (S.var o),h,?_⟩
    intro o
    change a (S.var o) = false ∨ a (S.var (T.next o)) = true
    rw [T.same_variable]
    cases a (S.var o) <;> simp

#print axioms copies_agree
#print axioms satisfiable_iff

end OccurrenceCycle
end Source
end CPGCycleNormalization
