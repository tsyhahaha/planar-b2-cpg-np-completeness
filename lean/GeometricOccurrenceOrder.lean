import OccurrenceCycleAdjacency
import Mathlib.Data.Prod.Lex

/-! A computable order on the actual occurrence identifiers: upper page from
left to right, then lower page from right to left. The identifier breaks ties
without requiring geometric separation as an input to the construction. -/

set_option autoImplicit false

namespace CPGGeometricOccurrenceOrder

variable {no nv nc : Nat}

def key (lower : Fin no → Bool) (x : Fin no → Int) (o : Fin no) :
    Bool ×ₗ (Int ×ₗ Fin no) :=
  toLex (lower o, toLex (if lower o then -x o else x o, o))

theorem key_injective (lower : Fin no → Bool) (x : Fin no → Int) :
    Function.Injective (key lower x) := by
  intro a b h
  exact congrArg (fun z : Bool ×ₗ (Int ×ₗ Fin no) => (ofLex (ofLex z).2).2) h

@[instance_reducible] def order (lower : Fin no → Bool) (x : Fin no → Int) : LinearOrder (Fin no) :=
  LinearOrder.lift' (key lower x) (key_injective lower x)

theorem upper_lt {lower : Fin no → Bool} {x : Fin no → Int} {a b : Fin no}
    (ha : lower a = false) (hb : lower b = false) :
    key lower x a < key lower x b ↔ x a < x b ∨ x a = x b ∧ a < b := by
  simp [key,Prod.Lex.toLex_lt_toLex,ha,hb]

theorem lower_lt {lower : Fin no → Bool} {x : Fin no → Int} {a b : Fin no}
    (ha : lower a = true) (hb : lower b = true) :
    key lower x a < key lower x b ↔ x b < x a ∨ x a = x b ∧ a < b := by
  simp [key,Prod.Lex.toLex_lt_toLex,ha,hb]

theorem across_pages {lower : Fin no → Bool} {x : Fin no → Int} {a b : Fin no}
    (ha : lower a = false) (hb : lower b = true) :
    key lower x a < key lower x b := by
  simp [key,Prod.Lex.toLex_lt_toLex,ha,hb]

def next (var : Fin no → Fin nv) (lower : Fin no → Bool) (x : Fin no → Int) :
    Equiv.Perm (Fin no) :=
  @CPGSortedOccurrences.permutation _ _ _ (order lower x) _ var

theorem next_same_variable (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) : var (next var lower x o) = var o :=
  @CPGSortedOccurrences.same_variable _ _ _ (order lower x) _ var o

theorem next_step (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) :
    (key lower x o < key lower x (next var lower x o) ∧
      ¬ ∃ p, var p = var o ∧ key lower x o < key lower x p ∧
        key lower x p < key lower x (next var lower x o)) ∨
    (∀ p, var p = var o → key lower x (next var lower x o) ≤ key lower x p ∧
      key lower x p ≤ key lower x o) :=
  @CPGSortedOccurrences.permutation_step _ _ _ (order lower x) _ var o

theorem next_interval_empty (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no)
    (hinc : key lower x o < key lower x (next var lower x o)) :
    ¬ ∃ p, var p = var o ∧ key lower x o < key lower x p ∧
      key lower x p < key lower x (next var lower x o) := by
  rcases next_step var lower x o with h|h
  · exact h.2
  · exact False.elim (not_lt_of_ge (h o rfl).1 hinc)

theorem upper_interval_empty (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) (ho : lower o = false)
    (hn : lower (next var lower x o) = false) (hx : x o < x (next var lower x o)) :
    ¬ ∃ p, var p = var o ∧ lower p = false ∧ x o < x p ∧
      x p < x (next var lower x o) := by
  rintro ⟨p,hv,hp,hleft,hright⟩
  exact next_interval_empty var lower x o ((upper_lt ho hn).mpr (Or.inl hx))
    ⟨p,hv,(upper_lt ho hp).mpr (Or.inl hleft),(upper_lt hp hn).mpr (Or.inl hright)⟩

theorem lower_interval_empty (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) (ho : lower o = true)
    (hn : lower (next var lower x o) = true) (hx : x (next var lower x o) < x o) :
    ¬ ∃ p, var p = var o ∧ lower p = true ∧ x (next var lower x o) < x p ∧ x p < x o := by
  rintro ⟨p,hv,hp,hleft,hright⟩
  exact next_interval_empty var lower x o ((lower_lt ho hn).mpr (Or.inl hx))
    ⟨p,hv,(lower_lt ho hp).mpr (Or.inl hright),(lower_lt hp hn).mpr (Or.inl hleft)⟩

/-- The upper-to-lower step uses the rightmost occurrence on each page. -/
theorem right_transition (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) (ho : lower o = false)
    (hn : lower (next var lower x o) = true) (p : Fin no) (hv : var p = var o) :
    (lower p = false → x p ≤ x o) ∧
      (lower p = true → x p ≤ x (next var lower x o)) := by
  have empty := next_interval_empty var lower x o (across_pages ho hn)
  constructor
  · intro hp
    by_contra hx
    have hx' : x o < x p := lt_of_not_ge hx
    exact empty ⟨p,hv,(upper_lt ho hp).mpr (Or.inl hx'),across_pages hp hn⟩
  · intro hp
    by_contra hx
    have hx' : x (next var lower x o) < x p := lt_of_not_ge hx
    exact empty ⟨p,hv,across_pages ho hp,(lower_lt hp hn).mpr (Or.inl hx')⟩

/-- The lower-to-upper wrap uses the leftmost occurrence on each page. -/
theorem left_transition (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no) (ho : lower o = true)
    (hn : lower (next var lower x o) = false) (p : Fin no) (hv : var p = var o) :
    (lower p = true → x o ≤ x p) ∧
      (lower p = false → x (next var lower x o) ≤ x p) := by
  have wrap : ∀ p, var p = var o → key lower x (next var lower x o) ≤ key lower x p ∧
      key lower x p ≤ key lower x o := by
    rcases next_step var lower x o with h|h
    · exact False.elim (lt_asymm h.1 (across_pages hn ho))
    · exact h
  constructor
  · intro hp
    by_contra hx
    exact not_lt_of_ge (wrap p hv).2 ((lower_lt ho hp).mpr (Or.inl (lt_of_not_ge hx)))
  · intro hp
    by_contra hx
    exact not_lt_of_ge (wrap p hv).1 ((upper_lt hp hn).mpr (Or.inl (lt_of_not_ge hx)))

/-- If the last-to-first step stays on one page, every occurrence in that
variable fiber is on that page. This includes the one-occurrence cycle. -/
theorem wrap_one_page (var : Fin no → Fin nv) (lower : Fin no → Bool)
    (x : Fin no → Int) (o : Fin no)
    (hwrap : ¬ key lower x o < key lower x (next var lower x o))
    (hpage : lower o = lower (next var lower x o))
    (p : Fin no) (hv : var p = var o) : lower p = lower o := by
  have bounds : key lower x (next var lower x o) ≤ key lower x p ∧
      key lower x p ≤ key lower x o := by
    rcases next_step var lower x o with h|h
    · exact False.elim (hwrap h.1)
    · exact h p hv
  cases ho : lower o <;> cases hp : lower p
  · rfl
  · exact False.elim (not_lt_of_ge bounds.2 (across_pages ho hp))
  · have hn : lower (next var lower x o) = true := hpage.symm.trans ho
    exact False.elim (not_lt_of_ge bounds.1 (across_pages hp hn))
  · rfl

def normalized (S : CPGSATNormalization.Input nv nc no)
    (lower : Fin no → Bool) (x : Fin no → Int) :=
  S.ordered (order lower x)

theorem normalized_satisfiable_iff (S : CPGSATNormalization.Input nv nc no)
    (lower : Fin no → Bool) (x : Fin no → Int) :
    (normalized S lower x).Satisfiable ↔ S.source.Satisfiable :=
  S.ordered_satisfiable_iff (order lower x)

#print axioms key_injective
#print axioms next_same_variable
#print axioms next_step
#print axioms upper_interval_empty
#print axioms lower_interval_empty
#print axioms right_transition
#print axioms left_transition
#print axioms wrap_one_page
#print axioms normalized_satisfiable_iff

end CPGGeometricOccurrenceOrder
