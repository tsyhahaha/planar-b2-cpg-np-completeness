import CycleRoutePieces

/-! Intersection control for first horizontal pieces. The no-stem-crossing
theorem and consecutive order intervals exclude unintended overlaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths CPGGeometricOccurrenceOrder

variable {no nv : Nat}

theorem y_eq_page (L : Layout no nv) (a b : Fin no) (h : L.y a = L.y b) :
    L.lower a = L.lower b := by
  cases ha : L.lower a <;> cases hb : L.lower b <;> simp_all [y]

theorem chosen_injective (L : Layout no nv) (incoming : Bool) :
    Function.Injective (fun o => L.chosen o incoming) := by
  cases incoming
  · exact fun _ _ h => h
  · exact L.next.injective

theorem copy_on_route (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (h : Trace (L.route M o incoming) (L.copyPoint r)) :
    r = L.chosen o incoming := by
  apply (L.route_stem_only_start hm hb hd o r incoming hv (L.copyPoint r) h rfl ?_).1
  cases hp : L.lower r <;> simp [copyPoint,y,hp]

theorem horizontal_same_start (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (he : L.chosen o incoming = L.chosen r other) (hne : (o,incoming) ≠ (r,other))
    (q : Int × Int) (hq : L.HorizontalPart M o incoming q)
    (hr : L.HorizontalPart M r other q) : q = L.copyPoint (L.chosen o incoming) := by
  have hbne : incoming ≠ other := by
    intro h
    subst other
    exact hne (Prod.ext (L.chosen_injective incoming he) rfl)
  have d1 := L.turn_direction hm hb hd o incoming
  have d2 := L.turn_direction hm hb hd r other
  unfold HorizontalPart at hr
  rw [← he] at hr d2
  apply Prod.ext
  · change q.1 = 2*L.x (L.chosen o incoming)
    have hl := hq.2.1
    have hu := hq.2.2
    have hl' := hr.2.1
    have hu' := hr.2.2
    cases hp : L.lower (L.chosen o incoming) <;> cases incoming <;> cases other
    all_goals try { exact False.elim (hbne rfl) }
    all_goals simp [hp] at d1 d2 <;> omega
  · exact hq.1

theorem external_horizontal_start (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hext : ¬ L.StraightStep o)
    (q : Int × Int) (hq : L.HorizontalPart M o incoming q)
    (hr : L.HorizontalPart M r other q) : L.chosen o incoming = L.chosen r other := by
  have hp : L.y (L.chosen o incoming) = L.y (L.chosen r other) := hq.1.symm.trans hr.1
  have b1 := L.chosen_band hb o incoming
  have b2 := L.chosen_band hb r other
  have hc := L.center_eq M o r hv
  rw [← hc] at b2
  have ht := L.vertical_outer M o incoming
  rw [← L.external_turn M o incoming hext] at ht
  have alternatives :
      (min (2*L.x (L.chosen o incoming)) (L.turnX M o incoming) ≤ 2*L.x (L.chosen r other) ∧
        2*L.x (L.chosen r other) ≤ max (2*L.x (L.chosen o incoming)) (L.turnX M o incoming)) ∨
      (min (2*L.x (L.chosen r other)) (L.turnX M r other) ≤ 2*L.x (L.chosen o incoming) ∧
        2*L.x (L.chosen o incoming) ≤ max (2*L.x (L.chosen r other)) (L.turnX M r other)) := by
    have h1 := hq.2
    have h2 := hr.2
    rcases ht with ht|ht <;> omega
  rcases alternatives with h|h
  · have hit : L.HorizontalPart M o incoming (L.copyPoint (L.chosen r other)) :=
      ⟨hp.symm,h⟩
    exact (L.copy_on_route hm hb hd o (L.chosen r other) incoming
      ((L.chosen_var r other).trans hv.symm) (L.horizontal_trace M o incoming _ hit)).symm
  · have hit : L.HorizontalPart M r other (L.copyPoint (L.chosen o incoming)) := ⟨hp,h⟩
    exact L.copy_on_route hm hb hd r (L.chosen o incoming) other
      ((L.chosen_var o incoming).trans hv) (L.horizontal_trace M r other _ hit)

theorem successor_le_later (L : Layout no nv) (o r : Fin no)
    (hv : L.var o = L.var r) (hi : L.increasing o)
    (ho : key L.lower L.x o < key L.lower L.x r) :
    key L.lower L.x (L.next o) ≤ key L.lower L.x r := by
  by_contra h
  exact next_interval_empty L.var L.lower L.x o hi
    ⟨r,hv.symm,ho,lt_of_not_ge h⟩

theorem straight_horizontal_bounds (L : Layout no nv) (hd : L.Distinct) (M : Int)
    (o : Fin no) (incoming : Bool) (h : L.StraightStep o) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) :
    (if L.lower o then 2*L.x (L.next o) ≤ q.1 ∧ q.1 ≤ 2*L.x o
      else 2*L.x o ≤ q.1 ∧ q.1 ≤ 2*L.x (L.next o)) ∧ q.2 = L.y o := by
  have order := L.increasing_x hd o h.1 h.2
  have hturn := L.straight_turn M o incoming h
  have hh := hq.2
  rw [hturn] at hh
  constructor
  · cases hp : L.lower o <;> cases incoming <;>
      simp only [hp,chosen,Bool.false_eq_true,if_false,if_true] at order hh ⊢ <;> omega
  · have hy : L.y (L.chosen o incoming) = L.y o := by simp only [y,L.chosen_page o incoming h.1]
    exact hq.1.trans hy

theorem ordered_straight_meet_copy (L : Layout no nv) {M : Int}
    (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (ho : L.StraightStep o) (hr : L.StraightStep r)
    (hk : key L.lower L.x o < key L.lower L.x r) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hq' : L.HorizontalPart M r other q) :
    q = L.copyPoint r := by
  have b1 := L.straight_horizontal_bounds hd M o incoming ho q hq
  have b2 := L.straight_horizontal_bounds hd M r other hr q hq'
  have hp := L.y_eq_page o r (b1.2.symm.trans b2.2)
  have hkey := L.successor_le_later o r hv ho.2 hk
  have hpn : L.lower (L.next o) = L.lower r := ho.1.symm.trans hp
  apply Prod.ext
  · change q.1 = 2*L.x r
    cases hpo : L.lower o
    · have hpr : L.lower r = false := hp.symm.trans hpo
      have hn : L.lower (L.next o) = false := hpn.trans hpr
      have hxr : L.x (L.next o) ≤ L.x r := by
        by_contra h
        exact not_lt_of_ge hkey ((upper_lt hpr hn).mpr (Or.inl (lt_of_not_ge h)))
      simp only [hpo,hpr,Bool.false_eq_true,if_false] at b1 b2
      omega
    · have hpr : L.lower r = true := hp.symm.trans hpo
      have hn : L.lower (L.next o) = true := hpn.trans hpr
      have hxr : L.x r ≤ L.x (L.next o) := by
        by_contra h
        exact not_lt_of_ge hkey ((lower_lt hpr hn).mpr (Or.inl (lt_of_not_ge h)))
      simp only [hpo,hpr,if_true] at b1 b2
      omega
  · exact b2.2

theorem same_straight_center (L : Layout no nv) (M : Int) (o : Fin no) (incoming other : Bool)
    (h : L.StraightStep o) (hne : incoming ≠ other) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hr : L.HorizontalPart M o other q) :
    q = L.clausePoint M o := by
  have hy := L.chosen_page o incoming h.1
  have hqy : q.2 = L.y o := by simpa only [y,hy] using hq.1
  have h1 := hq.2
  have h2 := hr.2
  rw [L.straight_turn M o incoming h] at h1
  rw [L.straight_turn M o other h] at h2
  have hx : q.1 = L.x o+L.x (L.next o) := by
    cases incoming <;> cases other <;> simp_all [chosen] <;> omega
  have hc : L.clausePoint M o = (L.x o+L.x (L.next o),L.y o) := by simp [clausePoint,h.1,h.2]
  rw [hc]
  exact Prod.ext hx hqy

theorem horizontal_pair (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hr : L.HorizontalPart M r other q) :
    (L.chosen o incoming = L.chosen r other ∧ q = L.copyPoint (L.chosen o incoming)) ∨
      (o = r ∧ q = L.clausePoint M o) := by
  by_cases ho : L.StraightStep o
  · by_cases hr' : L.StraightStep r
    · by_cases hor : o = r
      · subst r
        exact Or.inr ⟨rfl,L.same_straight_center M o incoming other ho
          (fun he => hne (Prod.ext rfl he)) q hq hr⟩
      · have hkey : key L.lower L.x o ≠ key L.lower L.x r :=
          fun h => hor (key_injective L.lower L.x h)
        rcases lt_or_gt_of_ne hkey with hkey|hkey
        · have he := L.ordered_straight_meet_copy hd o r incoming other hv ho hr' hkey q hq hr
          have ha := L.copy_on_route hm hb hd o r incoming hv.symm
            (he ▸ L.horizontal_trace M o incoming q hq)
          have hb' := L.copy_on_route hm hb hd r r other rfl
            (he ▸ L.horizontal_trace M r other q hr)
          exact Or.inl ⟨ha.symm.trans hb',he.trans (congrArg L.copyPoint ha)⟩
        · have he := L.ordered_straight_meet_copy hd r o other incoming hv.symm hr' ho hkey q hr hq
          have ha := L.copy_on_route hm hb hd o o incoming rfl
            (he ▸ L.horizontal_trace M o incoming q hq)
          have hb' := L.copy_on_route hm hb hd r o other hv
            (he ▸ L.horizontal_trace M r other q hr)
          exact Or.inl ⟨ha.symm.trans hb',he.trans (congrArg L.copyPoint ha)⟩
    · have hs := (L.external_horizontal_start hm hb hd r o other incoming hv.symm hr' q hr hq).symm
      exact Or.inl ⟨hs,L.horizontal_same_start hm hb hd o r incoming other hs hne q hq hr⟩
  · have hs := L.external_horizontal_start hm hb hd o r incoming other hv ho q hq hr
    exact Or.inl ⟨hs,L.horizontal_same_start hm hb hd o r incoming other hs hne q hq hr⟩

#print axioms horizontal_same_start
#print axioms external_horizontal_start
#print axioms ordered_straight_meet_copy
#print axioms horizontal_pair

end CPGVariableCycleRouting.Layout
