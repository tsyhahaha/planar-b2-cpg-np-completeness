import VariableCycleRouting

/-! Empty horizontal intervals and extreme endpoints for the variable-cycle
routes. The hypotheses concern occurrence coordinates and their sorted order,
not an assumed nonintersection of the constructed routes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths CPGGeometricOccurrenceOrder

variable {no nv : Nat}

theorem chosen_page (L : Layout no nv) (o : Fin no) (incoming : Bool)
    (hp : L.lower o = L.lower (L.next o)) :
    L.lower (L.chosen o incoming) = L.lower o := by
  cases incoming
  · rfl
  · exact hp.symm

theorem outward_at_copy_height (L : Layout no nv) (a r : Fin no) (q : Int × Int)
    (hy : q.2 = L.y a) (hout : if L.lower r then q.2 ≤ -2 else 2 ≤ q.2) :
    L.lower r = L.lower a := by
  cases ha : L.lower a <;> cases hr : L.lower r <;>
    simp only [y,ha,hr,Bool.false_eq_true,if_false,if_true] at hy hout ⊢ <;> omega

theorem increasing_x (L : Layout no nv) (hd : L.Distinct) (o : Fin no)
    (hp : L.lower o = L.lower (L.next o)) (hi : L.increasing o) :
    if L.lower o then L.x (L.next o) < L.x o else L.x o < L.x (L.next o) := by
  have hne := L.adjacent_x_ne hd o hp hi
  change key L.lower L.x o < key L.lower L.x (L.next o) at hi
  cases ho : L.lower o
  · have hn : L.lower (L.next o) = false := hp.symm.trans ho
    have h := (upper_lt ho hn).mp hi
    simp only [Bool.false_eq_true,if_false]
    rcases h with h|h
    · exact h
    · exact False.elim (hne h.1)
  · have hn : L.lower (L.next o) = true := hp.symm.trans ho
    have h := (lower_lt ho hn).mp hi
    simp only [if_true]
    rcases h with h|h
    · exact h
    · exact False.elim (hne h.1)

theorem adjacent_closed_interval (L : Layout no nv) (hd : L.Distinct) (o r : Fin no)
    (hv : L.var r = L.var o) (hp : L.lower o = L.lower (L.next o))
    (hr : L.lower r = L.lower o) (hi : L.increasing o)
    (hl : min (L.x o) (L.x (L.next o)) ≤ L.x r)
    (hu : L.x r ≤ max (L.x o) (L.x (L.next o))) : r = o ∨ r = L.next o := by
  by_cases hx : L.x r = L.x o
  · exact Or.inl (hd r o hv hr hx)
  by_cases hx' : L.x r = L.x (L.next o)
  · exact Or.inr (hd r (L.next o) (hv.trans (L.next_var o).symm) (hr.trans hp) hx')
  have horder := L.increasing_x hd o hp hi
  exfalso
  cases ho : L.lower o
  · have hn : L.lower (L.next o) = false := hp.symm.trans ho
    have hro : L.lower r = false := hr.trans ho
    simp only [ho,Bool.false_eq_true,if_false] at horder
    exact upper_interval_empty L.var L.lower L.x o ho hn horder
      ⟨r,hv,hro,by omega,by change L.x r < L.x (L.next o); omega⟩
  · have hn : L.lower (L.next o) = true := hp.symm.trans ho
    have hro : L.lower r = true := hr.trans ho
    simp only [ho,if_true] at horder
    exact lower_interval_empty L.var L.lower L.x o ho hn horder
      ⟨r,hv,hro,by change L.x (L.next o) < L.x r; omega,by omega⟩

theorem half_interval_clear (L : Layout no nv) (hd : L.Distinct) (o r : Fin no)
    (incoming : Bool) (hv : L.var r = L.var o)
    (hp : L.lower o = L.lower (L.next o))
    (hr : L.lower r = L.lower (L.chosen o incoming)) (hi : L.increasing o)
    (hl : min (2*L.x (L.chosen o incoming)) (L.x o+L.x (L.next o)) ≤ 2*L.x r)
    (hu : 2*L.x r ≤ max (2*L.x (L.chosen o incoming)) (L.x o+L.x (L.next o))) :
    r = L.chosen o incoming := by
  have hro := hr.trans (L.chosen_page o incoming hp)
  have hne := L.adjacent_x_ne hd o hp hi
  have ineq : min (L.x o) (L.x (L.next o)) ≤ L.x r ∧
      L.x r ≤ max (L.x o) (L.x (L.next o)) := by
    cases incoming <;> simp only [chosen,Bool.false_eq_true,if_false,if_true] at hl hu <;> omega
  rcases L.adjacent_closed_interval hd o r hv hp hro hi ineq.1 ineq.2 with he|he
  all_goals cases incoming <;> simp only [chosen,Bool.false_eq_true,if_false,if_true] at hl hu ⊢
  · exact he
  · have hx := congrArg L.x he
    exfalso
    omega
  · have hx := congrArg L.x he
    exfalso
    omega
  · exact he

theorem cross_extreme (L : Layout no nv) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (hp : L.lower o ≠ L.lower (L.next o))
    (hr : L.lower r = L.lower (L.chosen o incoming)) :
    if L.lower o then L.x (L.chosen o incoming) ≤ L.x r
      else L.x r ≤ L.x (L.chosen o incoming) := by
  cases ho : L.lower o
  · have hn : L.lower (L.next o) = true := by cases h : L.lower (L.next o) <;> simp_all
    have h := right_transition L.var L.lower L.x o ho hn r hv
    cases incoming
    · exact h.1 (hr.trans ho)
    · exact h.2 (hr.trans hn)
  · have hn : L.lower (L.next o) = false := by cases h : L.lower (L.next o) <;> simp_all
    have h := left_transition L.var L.lower L.x o ho hn r hv
    cases incoming
    · exact h.1 (hr.trans ho)
    · exact h.2 (hr.trans hn)

theorem wrap_extreme (L : Layout no nv) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (hp : L.lower o = L.lower (L.next o))
    (hi : ¬ L.increasing o) :
    if L.lower o == incoming then L.x r ≤ L.x (L.chosen o incoming)
      else L.x (L.chosen o incoming) ≤ L.x r := by
  have hr := wrap_one_page L.var L.lower L.x o hi hp r hv
  have bounds : key L.lower L.x (L.next o) ≤ key L.lower L.x r ∧
      key L.lower L.x r ≤ key L.lower L.x o := by
    rcases next_step L.var L.lower L.x o with h|h
    · exact False.elim (hi h.1)
    · exact h r hv
  cases ho : L.lower o <;> cases incoming
  all_goals simp [chosen]
  · by_contra hx
    exact not_lt_of_ge bounds.2 ((upper_lt ho (hr.trans ho)).mpr (Or.inl (by omega)))
  · have hn : L.lower (L.next o) = false := hp.symm.trans ho
    by_contra hx
    exact not_lt_of_ge bounds.1 ((upper_lt (hr.trans ho) hn).mpr (Or.inl (by omega)))
  · by_contra hx
    exact not_lt_of_ge bounds.2 ((lower_lt ho (hr.trans ho)).mpr (Or.inl (by omega)))
  · have hn : L.lower (L.next o) = true := hp.symm.trans ho
    by_contra hx
    exact not_lt_of_ge bounds.1 ((lower_lt (hr.trans ho) hn).mpr (Or.inl (by omega)))

theorem cross_horizontal_clear (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (hp : L.lower o ≠ L.lower (L.next o))
    (hr : L.lower r = L.lower (L.chosen o incoming))
    (hl : min (2*L.x (L.chosen o incoming)) (L.outer M o false) ≤ 2*L.x r)
    (hu : 2*L.x r ≤ max (2*L.x (L.chosen o incoming)) (L.outer M o false)) :
    r = L.chosen o incoming := by
  have hext := L.cross_extreme o r incoming hv hp hr
  have hband := L.chosen_band hb o incoming
  apply hd r (L.chosen o incoming) (hv.trans (L.chosen_var o incoming).symm) hr
  cases ho : L.lower o
  · simp only [ho,Bool.false_eq_true,if_false] at hext
    have hot : L.outer M o false = L.center M o+8*M := by simp [outer,ho]
    rw [hot] at hl hu
    omega
  · simp only [ho,if_true] at hext
    have hot : L.outer M o false = L.center M o-8*M := by simp [outer,ho]; omega
    rw [hot] at hl hu
    omega

theorem wrap_horizontal_clear (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (hp : L.lower o = L.lower (L.next o))
    (hi : ¬ L.increasing o) (hr : L.lower r = L.lower (L.chosen o incoming))
    (hl : min (2*L.x (L.chosen o incoming)) (L.outer M o incoming) ≤ 2*L.x r)
    (hu : 2*L.x r ≤ max (2*L.x (L.chosen o incoming)) (L.outer M o incoming)) :
    r = L.chosen o incoming := by
  have hext := L.wrap_extreme o r incoming hv hp hi
  have hband := L.chosen_band hb o incoming
  apply hd r (L.chosen o incoming) (hv.trans (L.chosen_var o incoming).symm) hr
  by_cases hside : (L.lower o == incoming) = true
  · simp only [hside,if_true] at hext
    have hot : L.outer M o incoming = L.center M o+8*M := by simp [outer,hside]
    rw [hot] at hl hu
    omega
  · simp only [hside,Bool.false_eq_true,if_false] at hext
    have hot : L.outer M o incoming = L.center M o-8*M := by simp [outer,hside]; omega
    rw [hot] at hl hu
    omega

/-- A cycle incidence can touch an outward original-clause stem only at its
own starting occurrence. This includes the empty-page singleton closure. -/
theorem route_stem_only_start (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming : Bool)
    (hv : L.var r = L.var o) (q : Int × Int)
    (hq : Trace (L.route M o incoming) q) (hx : q.1 = 2*L.x r)
    (hout : if L.lower r then q.2 ≤ -2 else 2 ≤ q.2) :
    r = L.chosen o incoming ∧ q = L.copyPoint r := by
  have rband : L.center M o-6*M < 2*L.x r ∧ 2*L.x r < L.center M o+6*M := by
    have h := hb r
    rw [hv] at h
    unfold center
    constructor <;> nlinarith
  have r_outer (corner : Bool) : 2*L.x r ≠ L.outer M o corner := by
    rcases L.outer_bounds M o corner with h|h <;> omega
  have finish (he : r = L.chosen o incoming) (hy : q.2 = L.y (L.chosen o incoming)) :
      r = L.chosen o incoming ∧ q = L.copyPoint r := by
    refine ⟨he,Prod.ext hx ?_⟩
    simpa only [copyPoint,he] using hy
  unfold route at hq
  dsimp only at hq
  split_ifs at hq with hpage hi
  · rcases (elbow_trace _ _ _ _ q).mp hq with hq|hq
    · have hr := L.outward_at_copy_height _ r q hq.1 hout
      apply finish (L.cross_horizontal_clear hm hb hd o r incoming hv hpage hr
        (by omega) (by omega)) hq.1
    · exact False.elim (r_outer false (hx.symm.trans hq.1))
  · have hp : L.lower o = L.lower (L.next o) := of_not_not hpage
    have hq' := (straight_trace _ _ _ q).mp hq
    have hr := L.outward_at_copy_height _ r q hq'.1 hout
    exact finish (L.half_interval_clear hd o r incoming hv hp hr hi
      (by omega) (by omega)) hq'.1
  · have hp : L.lower o = L.lower (L.next o) := of_not_not hpage
    rcases (around_trace _ _ _ _ _ q).mp hq with hq|hq|hq
    · have hr := L.outward_at_copy_height _ r q hq.1 hout
      exact finish (L.wrap_horizontal_clear hm hb hd o r incoming hv hp hi hr
        (by omega) (by omega)) hq.1
    · exact False.elim (r_outer incoming (hx.symm.trans hq.1))
    · have hr : L.lower r = L.lower (L.chosen o incoming) :=
        (wrap_one_page L.var L.lower L.x o hi hp r hv).trans (L.chosen_page o incoming hp).symm
      have hyr : L.y (L.chosen o incoming) = L.y r := by simp only [y,hr]
      have hyq : q.2 = -2*L.y r := hq.1.trans (congrArg (fun z : Int => -2*z) hyr)
      cases hl : L.lower r <;> simp only [y,hl,Bool.false_eq_true,if_false,if_true] at hyq hout <;> omega

theorem original_collision_only_start (L : Layout no nv) {M m : Int}
    (hm : 0 < M) (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming : Bool)
    (c : CPGBookCoordinates.Clause) (hc : c.Valid m) (hh : c.level m < M)
    (hx : c.LegAt M m (L.var r).val (L.x r)) (q : Int × Int)
    (hcycle : Trace (L.route M o incoming) q)
    (horiginal : Trace (c.routeOn M m (L.x r) (L.lower r)) q) :
    r = L.chosen o incoming ∧ q = L.copyPoint r := by
  obtain ⟨hv,hx',hout⟩ := L.original_collision_local hm hb o r incoming c hc hh hx q hcycle horiginal
  exact L.route_stem_only_start hm hb hd o r incoming hv q hcycle hx' hout

#print axioms adjacent_closed_interval
#print axioms half_interval_clear
#print axioms cross_extreme
#print axioms wrap_extreme
#print axioms route_stem_only_start
#print axioms original_collision_only_start

end CPGVariableCycleRouting.Layout
