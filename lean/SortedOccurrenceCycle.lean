import OccurrenceCycleConstruction
import SATNormalization
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum

/-! A computable cyclic permutation of arbitrary finite occurrences, ordered
within each variable fiber. The supplied LinearOrder may later be lifted from
the geometric upper-left-to-right / lower-right-to-left key. No noncomputable
equivFin enumeration or minimum fiber-size assumption is used. -/

set_option autoImplicit false

namespace CPGSortedOccurrences

variable {O V : Type} [Fintype O] [LinearOrder O] [DecidableEq V]
variable (var : O → V)

abbrev Fiber (v : V) := {o : O // var o = v}
def count (v : V) : Nat := Fintype.card (Fiber var v)

def fiberOrder (v : V) : Fin (count var v) ≃o Fiber var v :=
  Fintype.orderIsoFinOfCardEq (Fiber var v) rfl

def enumeration : (Sigma fun v => Fin (count var v)) ≃ O :=
  (Equiv.sigmaCongrRight (fun v => (fiberOrder var v).toEquiv)).trans (Equiv.sigmaFiberEquiv var)

theorem enumeration_variable (o : Sigma fun v => Fin (count var v)) :
    var (enumeration var o) = o.1 := (fiberOrder var o.1 o.2).property

theorem enumeration_order (v : V) (i j : Fin (count var v)) :
    enumeration var ⟨v,i⟩ < enumeration var ⟨v,j⟩ ↔ i < j :=
  (fiberOrder var v).lt_iff_lt

theorem rank_variable (o : O) : ((enumeration var).symm o).1 = var o := by
  simpa only [Equiv.apply_symm_apply] using
    (enumeration_variable var ((enumeration var).symm o)).symm

def permutation : Equiv.Perm O :=
  (enumeration var).symm.trans ((Equiv.sigmaCongrRight (fun v => finRotate (count var v))).trans
    (enumeration var))

theorem permutation_apply (o : O) : permutation var o =
    enumeration var (CPGCycleNormalization.successor (count var) ((enumeration var).symm o)) := rfl

theorem same_variable (o : O) : var (permutation var o) = var o := by
  rw [permutation_apply var,enumeration_variable var]
  exact rank_variable var o

theorem iterate_permutation (k : Nat) (o : O) : (permutation var)^[k] o =
    enumeration var ((CPGCycleNormalization.successor (count var))^[k] ((enumeration var).symm o)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,permutation_apply,Equiv.symm_apply_apply,
      Function.iterate_succ_apply']

theorem successor_reaches (a b : Sigma fun v => Fin (count var v)) (h : a.1 = b.1) :
    ∃ k : Nat, (CPGCycleNormalization.successor (count var))^[k] a = b := by
  rcases a with ⟨v,i⟩
  rcases b with ⟨w,j⟩
  dsimp at h
  subst w
  obtain ⟨k,hk⟩ := CPGCycleNormalization.rotate_reaches i j
  refine ⟨k,?_⟩
  rw [CPGCycleNormalization.successor_iterate,hk]

theorem reaches (o p : O) (h : var o = var p) :
    ∃ k : Nat, (permutation var)^[k] o = p := by
  have hr : ((enumeration var).symm o).1 = ((enumeration var).symm p).1 := by
    rw [rank_variable,rank_variable,h]
  obtain ⟨k,hk⟩ := successor_reaches var _ _ hr
  refine ⟨k,?_⟩
  rw [iterate_permutation,hk,Equiv.apply_symm_apply]

def sourceCycle {C : Type} (S : CPGCycleNormalization.Source V C O) : S.OccurrenceCycle where
  next := permutation S.var
  same_variable := same_variable S.var
  reaches := reaches S.var

theorem split_satisfiable_iff {C : Type} (S : CPGCycleNormalization.Source V C O) :
    (sourceCycle S).SplitSatisfiable ↔ S.Satisfiable :=
  CPGCycleNormalization.Source.OccurrenceCycle.satisfiable_iff S (sourceCycle S)

#print axioms enumeration_order
#print axioms same_variable
#print axioms reaches
#print axioms split_satisfiable_iff

end CPGSortedOccurrences

namespace CPGSATNormalization.Input

variable {nv nc no : Nat}

/-- The order is explicit; a geometry-derived order can be supplied without
changing the normalization or its satisfiability theorem. -/
def ordered (S : CPGSATNormalization.Input nv nc no) (ord : LinearOrder (Fin no)) :
    CPGSATCore.Instance no (nc+no) (no*3) :=
  letI := ord
  S.normalized (CPGSortedOccurrences.permutation S.source.var)

theorem ordered_satisfiable_iff (S : CPGSATNormalization.Input nv nc no)
    (ord : LinearOrder (Fin no)) : (S.ordered ord).Satisfiable ↔ S.source.Satisfiable := by
  letI := ord
  exact S.source_satisfiable_iff (CPGSortedOccurrences.permutation S.source.var)
    (CPGSortedOccurrences.same_variable S.source.var) (CPGSortedOccurrences.reaches S.source.var)

#print axioms ordered_satisfiable_iff

end CPGSATNormalization.Input
