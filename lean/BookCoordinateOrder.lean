import Mathlib.Tactic

/-! Arithmetic obligations for the explicit two-page incidence layout.
The equal-span tie-break puts three-literal clauses below two-literal clauses.
These inequalities are not yet the complete geometric layout theorem. -/

set_option autoImplicit false

namespace CPGBookCoordinates

def height (span : Int) (two : Bool) (m i : Int) : Int :=
  span*(2*m+2)+(if two then m+1 else 0)+i+10

theorem span_order {a b m i j : Int} (ha : a < b) (hm : 0 ≤ m)
    (hi : 0 ≤ i) (hi' : i < m) (hj : 0 ≤ j) (hj' : j < m)
    (ta tb : Bool) : height a ta m i < height b tb m j := by
  cases ta <;> cases tb <;> simp only [height,Bool.false_eq_true,ite_false,ite_true]
  all_goals nlinarith

theorem equal_span_three_below_two {a m i j : Int}
    (hi : 0 ≤ i) (hi' : i < m) (hj : 0 ≤ j) (hj' : j < m) :
    height a false m i < height a true m j := by
  simp [height]
  omega

theorem height_injective_index {a b m i j : Int} (hm : 0 ≤ m)
    (hi : 0 ≤ i) (hi' : i < m) (hj : 0 ≤ j) (hj' : j < m)
    (ta tb : Bool) (he : height a ta m i = height b tb m j) : i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have := span_order h hm hi hi' hj hj' ta tb
      omega
    · exact h
    · have := span_order h hm hj hj' hi hi' tb ta
      omega
  subst b
  cases ta <;> cases tb <;> simp [height] at he <;> omega

theorem height_bounds {a n m i : Int} (ha : 1 ≤ a) (han : a < n)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hi' : i < m) (two : Bool) :
    10 ≤ height a two m i ∧ height a two m i < (n+1)*(2*m+2)+20 := by
  cases two <;> simp only [height,Bool.false_eq_true,ite_false,ite_true]
  all_goals constructor <;> nlinarith

def start (M p h : Int) : Int := 10*M*p+3*M-h
def finish (M p h : Int) : Int := 10*M*p-3*M+h
def middle (M p : Int) : Int := 10*M*p

theorem shifted_lt {M p q a b : Int} (hm : 0 < M) (hp : p < q)
    (ha : a ≤ 3*M) (hb : -3*M ≤ b) : 10*M*p+a < 10*M*q+b := by
  nlinarith

theorem span_separated {M p q h k : Int} (hm : 0 < M) (hp : p ≤ q)
    (hh : 0 < h) (hh' : h < M) (hk : 0 < k) (hk' : k < M) :
    finish M p h < start M q k := by
  unfold finish start
  nlinarith

theorem clause_span {M p q h : Int} (hm : 0 < M) (hp : p < q)
    (hh : 0 < h) (hh' : h < M) : start M p h < finish M q h := by
  unfold start finish
  nlinarith

/-- A nested clause's left endpoint is to the right of the enclosing pocket's
left leg, whether that leg is the start or the middle of the outer clause. -/
theorem pocket_left {M p q h k : Int} (hm : 0 < M) (hp : p ≤ q)
    (hh : 0 < h) (hh' : h < M) (hk : 0 < k) (hk' : k < M) (height_lt : h < k)
    (at_start : Bool) :
    (if at_start then start M p k else middle M p) < start M q h := by
  rcases lt_or_eq_of_le hp with hp | rfl
  · cases at_start <;> simp [start,middle] <;> nlinarith
  · cases at_start <;> simp [start,middle] <;> omega

/-- The symmetric right boundary of an enclosing pocket. -/
theorem pocket_right {M p q h k : Int} (hm : 0 < M) (hp : p ≤ q)
    (hh : 0 < h) (hh' : h < M) (hk : 0 < k) (hk' : k < M) (height_lt : h < k)
    (at_finish : Bool) :
    finish M p h < (if at_finish then finish M q k else middle M q) := by
  rcases lt_or_eq_of_le hp with hp | rfl
  · cases at_finish <;> simp [finish,middle] <;> nlinarith
  · cases at_finish <;> simp [finish,middle] <;> omega

#print axioms span_order
#print axioms equal_span_three_below_two
#print axioms height_injective_index
#print axioms height_bounds
#print axioms span_separated
#print axioms pocket_left
#print axioms pocket_right

end CPGBookCoordinates
