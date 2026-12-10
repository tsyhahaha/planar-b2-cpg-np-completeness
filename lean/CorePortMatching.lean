/-!
Port cyclic-order matching for the variable gadget (Lemma 7 of the planar B2-CPG proof).

The variable gadget of Champseix, Galby, Munaro and Ries (DAM 2021 / arXiv:1903.01805v3,
Section 4.2, Figure 12a, p. 11) is the wheel `W4`: the rim `a-b-c-d-a` plus a hub `e`
joined to all four rim vertices. Its four terminals are the four rim edges, with
directly verified polarities:

  `ab` negative, `bc` positive, `cd` negative, `da` positive,

so polarity alternates around the rim. Substituting the gadget into a planar
embedding of the variable-clause incidence graph requires the connectors to
meet terminals in the cyclic order the embedding prescribes at the variable
vertex, with matching polarities, each terminal hosting at most one connector.

The alternating rim is a real constraint rather than a formality. A variable
with two positive and two negated occurrences could present the rotation
`(+,+,-,-)`, which no sub-selection of an alternating rim (in either orientation)
can host. The source problem bounds each variable to three occurrences
(`p + n ≤ 3`, `p, n ≤ 2`; in Dahlhaus et al.'s Planar Exactly 3-Bounded 3-SAT,
`{p, n} = {1, 2}`), so that rotation cannot arise.

This file proves universally (over all `pat : List Polarity`, not only a
hardcoded finite list) that:

  * `occurring_complete` : the 8-element representative list `occurring` covers
    every pattern with `pat.length ≤ 3` and `posCount pat ≤ 2`, `negCount pat ≤ 2`;
  * `all_bounded_patterns_matchable` : every such pattern is hostable by `rim`;
  * `matchable_rev_eq_fwd` : flipping the rim orientation yields the exact same
    matchability predicate for every `pat : List Polarity`;
  * `four_occurrence_unmatchable` and `four_occurrence_unmatchable_both_orientations` :
    `(+,+,-,-)` is not hostable in either orientation.

This file is self-contained: it imports nothing and uses only `Bool`, `Nat` and
`List`, so it can be checked in isolation.
-/

set_option autoImplicit false

namespace CPGCorePortMatching

/-- Polarity of a terminal or of an occurrence. `true` is positive. -/
abbrev Polarity := Bool

/-- The four terminals of `W4` in rim order, by polarity:
`ab` negative, `bc` positive, `cd` negative, `da` positive. -/
def rim : List Polarity := [false, true, false, true]

/-- Rotate a list left by `k`. -/
def rotate (l : List Polarity) (k : Nat) : List Polarity :=
  l.drop k ++ l.take k

/-- All rotations of `l`, including `l` itself. The explicit cons makes
`rotations []` equal `[[]]`, so the empty rotation is handled. -/
def rotations (l : List Polarity) : List (List Polarity) :=
  l :: (List.range l.length).map (rotate l)

/-- The sub-selection of an arbitrary 4-element rim `r` picked out by a
four-bit mask, read in rim order. Reading a subset of a cyclic sequence in the
induced order is exactly what a connector assignment sees. -/
def selectFrom (r : List Polarity) (mask : Nat) : List Polarity :=
  (List.range 4).filterMap fun i =>
    if mask / 2 ^ i % 2 = 1 then some (r.getD i false) else none

/-- Sub-selection of the forward `rim`. -/
def select (mask : Nat) : List Polarity :=
  selectFrom rim mask

/-- Can a rotation with this cyclic polarity pattern be hosted by rim `r`? -/
def matchableWith (r : List Polarity) (pat : List Polarity) : Bool :=
  (List.range 16).any fun mask =>
    let s := selectFrom r mask
    (s.length == pat.length) && (rotations s).contains pat

/-- Can a rotation with this cyclic polarity pattern be hosted by the forward rim? -/
def matchable (pat : List Polarity) : Bool :=
  matchableWith rim pat

/-- Can a rotation be hosted by either orientation of the rim? -/
def matchableAnyOrient (pat : List Polarity) : Bool :=
  matchableWith rim pat || matchableWith rim.reverse pat

/-- Number of positive occurrences in a polarity word. -/
def posCount (l : List Polarity) : Nat :=
  (l.filter (fun b => b)).length

/-- Number of negative occurrences in a polarity word. -/
def negCount (l : List Polarity) : Nat :=
  (l.filter (fun b => !b)).length

/-- The distinct cyclic polarity words that can occur at a variable vertex with
`p + n ≤ 3` and `p, n ≤ 2`:
`()`, `(-)`, `(+)`, `(-,-)`, `(+,-)`, `(+,+)`, `(+,-,-)`, `(+,-,+)`. -/
def occurring : List (List Polarity) :=
  [[],
   [false],
   [true],
   [false, false],
   [true, false],
   [true, true],
   [true, false, false],
   [true, false, true]]

/-- Finite check on the 8 cyclic representatives. -/
theorem all_occurring_matchable : occurring.all matchable = true := by decide

/-- Completeness of `occurring`: every polarity list with `length ≤ 3` and at
most two positives and two negatives is a rotation of a member of `occurring`. -/
theorem occurring_complete (pat : List Polarity)
    (hlen : pat.length ≤ 3) (hpos : posCount pat ≤ 2) (hneg : negCount pat ≤ 2) :
    occurring.any (fun rep => (rotations rep).contains pat) = true := by
  match pat with
  | [] => decide
  | [a] => cases a <;> decide
  | [a, b] => cases a <;> cases b <;> decide
  | [a, b, c] =>
      cases a <;> cases b <;> cases c
      · exfalso; revert hneg; decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exfalso; revert hpos; decide
  | _ :: _ :: _ :: _ :: _ => simp at hlen

/-- Universal Lemma 7: every polarity rotation with `p + n ≤ 3` and `p, n ≤ 2`
(in particular every Dahlhaus et al. rotation with `{p, n} = {1, 2}`) is
hostable by the alternating rim. -/
theorem all_bounded_patterns_matchable (pat : List Polarity)
    (hlen : pat.length ≤ 3) (hpos : posCount pat ≤ 2) (hneg : negCount pat ≤ 2) :
    matchable pat = true := by
  match pat with
  | [] => decide
  | [a] => cases a <;> decide
  | [a, b] => cases a <;> cases b <;> decide
  | [a, b, c] =>
      cases a <;> cases b <;> cases c
      · exfalso; revert hneg; decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exfalso; revert hpos; decide
  | _ :: _ :: _ :: _ :: _ => simp at hlen

/-- Every sub-selection of any 4-element rim has length at most 4. -/
private theorem selectFrom_length_le_four (r : List Polarity) (mask : Nat) :
    (selectFrom r mask).length ≤ 4 := by
  unfold selectFrom
  have h1 : ((List.range 4).filterMap fun i =>
      if mask / 2 ^ i % 2 = 1 then some (r.getD i false) else none).length ≤
      (List.range 4).length := List.length_filterMap_le _ _
  simpa using h1

/-- No pattern of length > 4 can be hosted by a 4-element rim. -/
private theorem matchableWith_of_length_gt_four (r pat : List Polarity) (h : 4 < pat.length) :
    matchableWith r pat = false := by
  unfold matchableWith
  rw [List.any_eq_false]
  intro mask _
  have hle := selectFrom_length_le_four r mask
  have hne : ((selectFrom r mask).length == pat.length) = false := by
    rw [beq_eq_false_iff_ne]
    omega
  simp [hne]

/-- Flipping the alternating rim preserves matchability for EVERY pattern
`pat : List Polarity` (since `[false, true, false, true].reverse` is a rotation
of `[false, true, false, true]`). -/
theorem matchable_rev_eq_fwd (pat : List Polarity) :
    matchableWith rim.reverse pat = matchableWith rim pat := by
  match pat with
  | [] => decide
  | [a] => cases a <;> decide
  | [a, b] => cases a <;> cases b <;> decide
  | [a, b, c] => cases a <;> cases b <;> cases c <;> decide
  | [a, b, c, d] => cases a <;> cases b <;> cases c <;> cases d <;> decide
  | a :: b :: c :: d :: e :: rest =>
      have hgt : 4 < (a :: b :: c :: d :: e :: rest).length := by simp
      rw [matchableWith_of_length_gt_four rim.reverse _ hgt,
          matchableWith_of_length_gt_four rim _ hgt]

/-- The reversed rim is itself a rotation of `rim`. -/
theorem rev_rim_in_rotations : (rotations rim).contains rim.reverse = true := by decide

/-- The excluded case. A variable occurring four times, twice positively and
twice negatively, can present the rotation `(+,+,-,-)`, and the alternating rim
cannot host it. Hence Lemma 7 genuinely depends on the three-occurrence bound
of the source problem. -/
theorem four_occurrence_unmatchable : matchable [true, true, false, false] = false := by
  decide

/-- `(+,+,-,-)` is unmatchable under BOTH rim orientations. -/
theorem four_occurrence_unmatchable_both_orientations :
    matchableAnyOrient [true, true, false, false] = false := by
  decide

/-- The other four-occurrence rotation, the alternating one, is hostable. So
the obstruction is specifically the non-alternating pattern. -/
theorem four_occurrence_alternating : matchable [false, true, false, true] = true := by
  decide

/-- Polarity alternates around the rim. Recorded so that a change to `rim`
breaks this theorem rather than silently invalidating the argument. -/
theorem rim_alternates :
    rim = [false, true, false, true] ∧
    (List.range 4).all (fun i => rim.getD i false != rim.getD ((i + 1) % 4) false) = true := by
  decide

/-- Each polarity class supplies exactly two terminals. -/
theorem rim_two_each :
    (rim.filter (fun b => b)).length = 2 ∧ (rim.filter (fun b => !b)).length = 2 := by
  decide

#print axioms all_occurring_matchable
#print axioms occurring_complete
#print axioms all_bounded_patterns_matchable
#print axioms matchable_rev_eq_fwd
#print axioms rev_rim_in_rotations
#print axioms four_occurrence_unmatchable
#print axioms four_occurrence_unmatchable_both_orientations
#print axioms four_occurrence_alternating
#print axioms rim_alternates
#print axioms rim_two_each

end CPGCorePortMatching
