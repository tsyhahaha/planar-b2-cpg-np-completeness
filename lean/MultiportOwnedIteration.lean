import MultiportOwnedStep

/-! Replace a finite family in any finite-set induction order. The result
retains a derivation showing it was built by the specified patches, not just
an existential unrelated planar map. The edge count is exact. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState
open Complexity Complexity.Planar

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}

inductive Built (S₀ : State arity owner order ∅) (D : (v : U) → Patch arity owner order v) :
    {done : Finset U} → State arity owner order done → Prop
  | initial : Built S₀ D S₀
  | add {done : Finset U} (S : State arity owner order done) (h : Built S₀ D S)
      (v : U) (hv : v∉done) : Built S₀ D (Step.step S v hv (D v))

theorem exists_built (S₀ : State arity owner order ∅) (D : (v : U) → Patch arity owner order v)
    (done : Finset U) : ∃ S : State arity owner order done, Built S₀ D S := by
  induction done using Finset.induction with
  | empty => exact ⟨S₀,Built.initial⟩
  | @insert v done hv ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨Step.step S v hv (D v),Built.add S hS v hv⟩

theorem Built.edge_count {S₀ : State arity owner order ∅} {D : (v : U) → Patch arity owner order v}
    {done : Finset U} {S : State arity owner order done} (h : Built S₀ D S) :
    S.e=S₀.e+∑ v∈done, (D v).e := by
  induction h with
  | initial => simp
  | @add done S h v hv ih =>
    change S.e+(D v).e=S₀.e+∑ w∈insert v done, (D w).e
    rw [Finset.sum_insert hv,ih]
    omega

omit [DecidableEq U] in
theorem full_no_source [Fintype U] (S : State arity owner order Finset.univ)
    (x : Fin S.n) : ∃ a : V, S.ends x=Sum.inr a := by
  cases h : S.ends x with
  | inl v => exact False.elim (S.left_fresh x v h (Finset.mem_univ v))
  | inr a => exact ⟨a,rfl⟩

theorem exists_full [Fintype U] (S₀ : State arity owner order ∅)
    (D : (v : U) → Patch arity owner order v) :
    ∃ S : State arity owner order Finset.univ,
      Built S₀ D S ∧ S.e=S₀.e+∑ v, (D v).e ∧ ∀ x, ∃ a : V, S.ends x=Sum.inr a := by
  obtain ⟨S,hS⟩ := exists_built S₀ D Finset.univ
  exact ⟨S,hS,hS.edge_count,full_no_source S⟩

#print axioms exists_built
#print axioms Built.edge_count
#print axioms full_no_source
#print axioms exists_full

end CPGMultiportOwnedState
