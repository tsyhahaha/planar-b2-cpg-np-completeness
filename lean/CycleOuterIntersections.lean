import CycleRoutePieces

/-! All cycle-piece intersection cases involving an outer vertical or the
empty-page closing horizontal. Only a common implication center can remain. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths

variable {no nv : Nat}

theorem horizontal_at_outer (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hr : L.VerticalPart M r other q) :
    ¬ L.StraightStep o ∧ q.1 = L.turnX M o incoming := by
  have band := L.chosen_band hb o incoming
  have axis := L.vertical_axis M r other q hr
  have boundary := L.vertical_outer M r other
  have hc := L.center_eq M o r hv
  rw [← hc,← axis] at boundary
  have hbound := hq.2
  have hn : ¬ L.StraightStep o := by
    intro hs
    have ha := L.chosen_band hb o false
    have hb' := L.chosen_band hb o true
    simp only [chosen,Bool.false_eq_true,if_false,if_true] at ha hb'
    rw [L.straight_turn M o incoming hs] at hbound
    rcases boundary with h|h <;> omega
  refine ⟨hn,?_⟩
  have turn := L.vertical_outer M o incoming
  rw [← L.external_turn M o incoming hn] at turn
  rcases boundary with b|b <;> rcases turn with t|t <;> omega

theorem horizontal_vertical_impossible (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hr : L.VerticalPart M r other q) : False := by
  obtain ⟨hns,haxis⟩ := L.horizontal_at_outer hm hb o r incoming other hv q hq hr
  have he : L.verticalX M o incoming = L.verticalX M r other := by
    rw [← L.external_turn M o incoming hns]
    exact haxis.symm.trans (L.vertical_axis M r other q hr)
  have hor := L.vertical_channel_unique hm hd o r incoming other hv
    (L.external_kind o hns) (L.vertical_kind M r other q hr) he
  subst r
  have hne' : incoming ≠ other := fun h => hne (Prod.ext rfl h)
  rcases hr with h|h
  · have hy := hq.1
    have hh := h.2.2
    have hp : L.lower o ≠ L.lower (L.next o) := h.1
    cases ho : L.lower o <;> cases hn : L.lower (L.next o)
    all_goals try { exact hp (ho.trans hn.symm) }
    all_goals cases incoming <;> cases other <;> simp_all [chosen,y] <;> omega
  · have hp := h.1.1
    have hi := h.1.2
    have ht : L.turnX M o incoming = L.outer M o incoming := by simp [turnX,hp,hi]
    have ho := h.2.1
    rw [ht] at haxis
    have heq : L.outer M o incoming = L.outer M o other := haxis.symm.trans ho
    cases hb' : L.lower o <;> cases incoming <;> cases other
    all_goals try { exact hne' rfl }
    all_goals simp [outer,hb'] at heq <;> omega

theorem vertical_pair_center (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : L.VerticalPart M o incoming q) (hr : L.VerticalPart M r other q) :
    o = r ∧ q = L.clausePoint M o := by
  have he := (L.vertical_axis M o incoming q hq).symm.trans (L.vertical_axis M r other q hr)
  have hor := L.vertical_channel_unique hm hd o r incoming other hv
    (L.vertical_kind M o incoming q hq) (L.vertical_kind M r other q hr) he
  subst r
  have hne' : incoming ≠ other := fun h => hne (Prod.ext rfl h)
  refine ⟨rfl,?_⟩
  rcases hq with hq|hq <;> rcases hr with hr|hr
  · have hp : L.lower o ≠ L.lower (L.next o) := hq.1
    have hx := hq.2.1
    have hy1 := hq.2.2
    have hy2 := hr.2.2
    have hqy : q.2 = 0 := by
      cases ho : L.lower o <;> cases hn : L.lower (L.next o)
      all_goals try { exact False.elim (hp (ho.trans hn.symm)) }
      all_goals cases incoming <;> cases other <;> simp_all [chosen,y] <;> omega
    simp only [clausePoint,if_pos hp]
    exact Prod.ext hx hqy
  · exact False.elim (L.wrap_cross_impossible o o rfl hr.1 hq.1)
  · exact False.elim (L.wrap_cross_impossible o o rfl hq.1 hr.1)
  · have heq := hq.2.1.symm.trans hr.2.1
    exfalso
    cases hp : L.lower o <;> cases incoming <;> cases other
    all_goals try { exact hne' rfl }
    all_goals simp [outer,hp] at heq <;> omega

theorem horizontal_closing_impossible (L : Layout no nv) (M : Int) (o r : Fin no)
    (incoming other : Bool) (q : Int × Int)
    (hq : L.HorizontalPart M o incoming q) (hr : L.ClosingPart M r other q) : False := by
  have hy := hq.1
  have hy' := hr.2.1
  cases ho : L.lower (L.chosen o incoming) <;> cases hr' : L.lower (L.chosen r other) <;>
    simp only [y,ho,hr',Bool.false_eq_true,if_false,if_true] at hy hy' <;> omega

theorem closing_vertical_impossible (L : Layout no nv) {M : Int} (hm : 0 < M)
    (o r : Fin no) (incoming other : Bool) (hv : L.var o = L.var r)
    (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : L.ClosingPart M o incoming q) (hr : L.VerticalPart M r other q) : False := by
  rcases hr with hr|hr
  · exact L.wrap_cross_impossible o r hv hq.1 hr.1
  · have hor := L.wrap_unique o r hv hq.1.2 hr.1.2
    subst r
    have hne' : incoming ≠ other := fun h => hne (Prod.ext rfl h)
    have hx := hq.2.2
    have hx' := hr.2.1
    cases hp : L.lower o <;> cases incoming <;> cases other <;> simp_all [outer] <;> omega

theorem closing_pair_center (L : Layout no nv) (M : Int) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : L.ClosingPart M o incoming q) (hr : L.ClosingPart M r other q) :
    o = r ∧ q = L.clausePoint M o := by
  have hor := L.wrap_unique o r hv hq.1.2 hr.1.2
  subst r
  have hne' : incoming ≠ other := fun h => hne (Prod.ext rfl h)
  refine ⟨rfl,?_⟩
  have h1 := hq.2.2
  have h2 := hr.2.2
  have hy : L.y (L.chosen o incoming) = L.y o := by
    simp only [y,L.chosen_page o incoming hq.1.1]
  have hqy : q.2 = -2*L.y o := by simpa only [hy] using hq.2.1
  have hqx : q.1 = L.center M o := by
    cases hp : L.lower o <;> cases incoming <;> cases other <;> simp_all [outer] <;> omega
  have hc : L.clausePoint M o = (L.center M o,-2*L.y o) := by simp [clausePoint,hq.1.1,hq.1.2]
  rw [hc]
  exact Prod.ext hqx hqy

#print axioms horizontal_vertical_impossible
#print axioms vertical_pair_center
#print axioms horizontal_closing_impossible
#print axioms closing_vertical_impossible
#print axioms closing_pair_center

end CPGVariableCycleRouting.Layout
