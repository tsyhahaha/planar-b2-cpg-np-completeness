import CycleNormalization
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! A concrete cyclic successor on enumerated occurrences. Any ordering of
each variable's occurrences can be used here; geometric circular order is a
separate obligation. This discharges the normalization reachability contract. -/

set_option autoImplicit false

namespace CPGCycleNormalization

theorem rotate_reaches {n : Nat} (i j : Fin n) :
    ∃ k : Nat, (finRotate n)^[k] i = j := by
  letI := i.neZero
  refine ⟨(j-i).val,?_⟩
  have h := congrFun (finCycle_eq_finRotate_iterate (k := j-i)) i
  rw [←h,finCycle_apply]
  abel

def successor {V : Type} (count : V → Nat) (o : Sigma fun v => Fin (count v)) :
    Sigma fun v => Fin (count v) := ⟨o.1,finRotate (count o.1) o.2⟩

theorem successor_iterate {V : Type} (count : V → Nat)
    (o : Sigma fun v => Fin (count v)) (k : Nat) :
    (successor count)^[k] o = ⟨o.1,(finRotate (count o.1))^[k] o.2⟩ := by
  induction k with
  | zero => cases o; rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      rfl

theorem successor_injective {V : Type} (count : V → Nat) :
    Function.Injective (successor count) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hw : v = w := congrArg Sigma.fst h
  subst w
  have hi : finRotate (count v) i = finRotate (count v) j := by simpa [successor] using h
  have := (finRotate (count v)).injective hi
  subst j
  rfl

def enumeratedCycle {V C : Type} (count : V → Nat)
    (S : Source V C (Sigma fun v => Fin (count v)))
    (hvar : ∀ o, S.var o = o.1) : S.OccurrenceCycle where
  next := successor count
  same_variable o := by rw [hvar,hvar]; rfl
  reaches o p h := by
    rw [hvar,hvar] at h
    rcases o with ⟨v,i⟩
    rcases p with ⟨w,j⟩
    dsimp at h
    subst w
    obtain ⟨k,hk⟩ := rotate_reaches i j
    refine ⟨k,?_⟩
    rw [successor_iterate]
    exact congrArg (fun z : Fin (count v) => (⟨v,z⟩ : Sigma fun w => Fin (count w))) hk

theorem enumerated_satisfiable_iff {V C : Type} (count : V → Nat)
    (S : Source V C (Sigma fun v => Fin (count v)))
    (hvar : ∀ o, S.var o = o.1) :
    (enumeratedCycle count S hvar).SplitSatisfiable ↔ S.Satisfiable :=
  Source.OccurrenceCycle.satisfiable_iff S (enumeratedCycle count S hvar)

#print axioms rotate_reaches
#print axioms successor_injective
#print axioms enumerated_satisfiable_iff

end CPGCycleNormalization
