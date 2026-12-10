import FirstReturnSegment

/-! First-return restrictions compose. The proof retains the no-intermediate-
retained-dart condition, so this is stronger than mere orbit simulation. -/

set_option autoImplicit false

namespace CPGFirstReturn
open Complexity

theorem lift_first {A B : Type} {p : A → A} {q : B → B} {i : B → A}
    (hi : Function.Injective i) (hp : Induces p q i) (keep : B → Prop)
    {x y : B} (h : First q keep x y) : First p (i '' {z | keep z}) (i x) (i y) := by
  obtain ⟨k,hk,he,ha⟩ := h
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have hfirst : First p (i '' {z | keep z}) (i x) (i (q x)) :=
      weaken (hp x) (by rintro z ⟨w,_,rfl⟩; exact ⟨w,rfl⟩)
    by_cases h0 : k=0
    · subst k
      have hxy : q x=y := he
      simpa only [hxy] using hfirst
    · have htail : First p (i '' {z | keep z}) (i (q x)) (i y) :=
        ih (by omega) he (by
          intro t ht htk
          exact ha (t+1) (by omega) (by omega))
      apply append hfirst htail
      rintro ⟨z,hz,heq⟩
      have hzq : z=q x := hi heq
      change keep z at hz
      exact ha 1 (by omega) (by omega) (by simpa only [iterate,←hzq] using hz)

theorem induces_comp {A B C : Type} {p : A → A} {q : B → B} {r : C → C}
    {i : B → A} {j : C → B} (hi : Function.Injective i)
    (hp : Induces p q i) (hq : Induces q r j) : Induces p r (i ∘ j) := by
  intro x
  have h := lift_first hi hp (Set.range j) (hq x)
  have he : (fun a => a ∈ i '' {z | z ∈ Set.range j})=Set.range (i ∘ j) := by
    funext a
    apply propext
    constructor
    · rintro ⟨b,⟨c,rfl⟩,rfl⟩
      exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨j c,⟨c,rfl⟩,rfl⟩
  change First p (fun a => a ∈ i '' {z | z ∈ Set.range j}) (i (j x)) (i (j (r x))) at h
  rw [he] at h
  exact h

#print axioms lift_first
#print axioms induces_comp

end CPGFirstReturn
