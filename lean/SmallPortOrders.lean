import CorePortPatchCertificates

/-! A transitive two/three-port cycle has precisely one/two orientations.
The constants are the actual finite clause patch orders, not fresh templates. -/

set_option autoImplicit false

namespace CPGSmallPortOrders
open CPGCorePortPatches

theorem two (R : Equiv.Perm (Fin 2)) (hn : ∀ i, R i≠i) : R=ClauseTwo.order := by
  have h : ∀ a b : Fin 2, a≠0 → b≠1 → a=1 ∧ b=0 := by decide
  obtain ⟨h0,h1⟩ := h (R 0) (R 1) (hn 0) (hn 1)
  apply Equiv.ext
  intro i
  fin_cases i <;> simp_all [ClauseTwo.order]

theorem three (R : Equiv.Perm (Fin 3)) (hn : ∀ i, R i≠i) :
    R=ClauseThree.order ∨ R=ClauseThreeReverse.order := by
  have h : ∀ a b c : Fin 3, a≠0 → b≠1 → c≠2 → a≠b → a≠c → b≠c →
      (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) := by decide
  have h01 : R 0≠R 1 := R.injective.ne (by decide)
  have h02 : R 0≠R 2 := R.injective.ne (by decide)
  have h12 : R 1≠R 2 := R.injective.ne (by decide)
  rcases h (R 0) (R 1) (R 2) (hn 0) (hn 1) (hn 2) h01 h02 h12 with
    ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> simp_all [ClauseThree.order]
  · right
    apply Equiv.ext
    intro i
    fin_cases i <;> simp_all [ClauseThreeReverse.order]

#print axioms two
#print axioms three

end CPGSmallPortOrders
