import MultiportOwnedIteration

/-! Every original dart has a unique source port. Replacement only appends
darts, and an unprocessed port keeps its original numerical index. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState
open Complexity Complexity.Planar CPGMultiportBoundary

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}

namespace State
variable {done : Finset U} (S : State arity owner order done)

omit [DecidableEq U] in
theorem index_none_iff (v : U) (hv : v∉done) (x : Fin S.n) :
    (S.ports v hv).index x=none ↔ S.ends x≠Sum.inl v := by
  constructor
  · intro hn he
    obtain ⟨i,hi⟩ := (S.port_spec v hv x).mp he
    have hh := (S.ports v hv).toPorts.index_dart i
    rw [hi,hn] at hh
    cases hh
  · intro he
    cases hx : (S.ports v hv).index x with
    | none => rfl
    | some i =>
      have hi := (S.ports v hv).toPorts.dart_of_index hx
      exact False.elim (he ((congrArg S.ends hi).symm.trans (S.port_end v hv i)))

variable (S₀ : State arity owner order ∅)

def sourceDart (p : (v : U) × Fin (arity v)) : Fin S₀.n :=
  (S₀.ports p.1 (by simp)).dart p.2

omit [DecidableEq U] in
theorem sourceDart_injective : Function.Injective S₀.sourceDart := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hv : v=w := by
    have hh := congrArg S₀.ends h
    simp only [sourceDart,S₀.port_end,Sum.inl.injEq] at hh
    exact hh
  subst w
  have hi : i=j := (S₀.ports v (by simp)).toPorts.injective h
  subst j
  rfl

omit [DecidableEq U] in
theorem sourceDart_surjective : Function.Surjective S₀.sourceDart := by
  intro x
  cases hx : S₀.ends x with
  | inl v =>
    obtain ⟨i,hi⟩ := (S₀.port_spec v (by simp) x).mp hx
    exact ⟨⟨v,i⟩,hi⟩
  | inr a =>
    have hh := S₀.right_owned x a hx
    simp at hh

noncomputable def portEquiv : ((v : U) × Fin (arity v)) ≃ Fin S₀.n :=
  Equiv.ofBijective S₀.sourceDart ⟨S₀.sourceDart_injective,S₀.sourceDart_surjective⟩

#print axioms index_none_iff
#print axioms sourceDart_injective
#print axioms sourceDart_surjective

end State

namespace Built
variable {S₀ : State arity owner order ∅} {D : (v : U) → Patch arity owner order v}
  {done : Finset U} {S : State arity owner order done} (h : Built S₀ D S)

include h in
theorem size_le : S₀.n ≤ S.n := by
  induction h with
  | initial => exact Nat.le_refl _
  | @add done S h v hv ih =>
    change S₀.n ≤ S.n+(D v).n
    omega

def initialDart (x : Fin S₀.n) : Fin S.n := Fin.castLE h.size_le x

@[simp] theorem initialDart_val (x : Fin S₀.n) : (h.initialDart x).val=x.val := rfl

include h in
theorem remaining_val : ∀ (v : U) (hv : v∉done) (i : Fin (arity v)),
    ((S.ports v hv).dart i).val=(S₀.sourceDart ⟨v,i⟩).val := by
  induction h with
  | initial => intros; rfl
  | @add done S h v hv ih =>
    intro w hw i
    change ((S.ports w (Step.not_insert_iff.mp hw).2).dart i).val=_
    exact ih w (Step.not_insert_iff.mp hw).2 i

theorem remaining_dart (v : U) (hv : v∉done) (i : Fin (arity v)) :
    (S.ports v hv).dart i=h.initialDart (S₀.sourceDart ⟨v,i⟩) :=
  Fin.ext (h.remaining_val v hv i)

theorem initialDart_add (v : U) (hv : v∉done) (x : Fin S₀.n) :
    (Built.add S h v hv).initialDart x=Fin.castAdd (D v).n (h.initialDart x) := by
  apply Fin.ext
  rfl

theorem initialDart_edge (x : Fin S₀.n) :
    S.map.edge (h.initialDart x)=h.initialDart (S₀.map.edge x) := by
  induction h with
  | initial => rfl
  | @add done S h v hv ih =>
    rw [initialDart_add,initialDart_add]
    change (Step.map S v hv (D v)).edge (Fin.castAdd (D v).n (h.initialDart x))=_
    rw [Step.map,CPGMultiportSplice.edge_old,ih]

#print axioms size_le
#print axioms remaining_dart
#print axioms initialDart_edge

end Built
end CPGMultiportOwnedState
