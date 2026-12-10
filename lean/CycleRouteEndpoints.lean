import CycleStemSeparation

/-! Endpoint agreement and the horizontal departure directions of the actual
cyclic implication incidences. These interfaces are used by template wiring. -/

set_option autoImplicit false

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths

variable {no nv : Nat}

def clausePoint (L : Layout no nv) (M : Int) (o : Fin no) : Int × Int :=
  if L.lower o ≠ L.lower (L.next o) then (L.outer M o false,0)
  else if L.increasing o then (L.x o+L.x (L.next o),L.y o)
  else (L.center M o,-2*L.y o)

theorem route_first (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    (L.route M o incoming).headD (0,0) = L.copyPoint (L.chosen o incoming) := by
  unfold route
  dsimp only
  split_ifs <;> rfl

theorem route_last (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    (L.route M o incoming).getLastD (0,0) = L.clausePoint M o := by
  unfold route clausePoint
  dsimp only
  split_ifs with hp hi
  · rfl
  · have hy : L.y (L.chosen o incoming) = L.y o := by
      simp only [y,L.chosen_page o incoming (of_not_not hp)]
    simp [straight,hy]
  · have hy : L.y (L.chosen o incoming) = L.y o := by
      simp only [y,L.chosen_page o incoming (of_not_not hp)]
    simp [around,hy]

theorem route_length (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    2 ≤ (L.route M o incoming).length ∧ (L.route M o incoming).length ≤ 4 := by
  unfold route
  dsimp only
  split_ifs <;> simp [straight,elbow,around]

theorem route_departure (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o : Fin no) (incoming : Bool) :
    ((L.route M o incoming).getD 1 (0,0)).2 = L.y (L.chosen o incoming) ∧
      (if L.lower (L.chosen o incoming) == incoming then
        2*L.x (L.chosen o incoming) < ((L.route M o incoming).getD 1 (0,0)).1
       else ((L.route M o incoming).getD 1 (0,0)).1 < 2*L.x (L.chosen o incoming)) := by
  have band := L.chosen_band hb o incoming
  unfold route
  dsimp only
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · rw [if_pos hp]
    simp only [elbow,List.getD_cons_succ,List.getD_cons_zero,Prod.fst,Prod.snd,true_and]
    cases ho : L.lower o <;> cases hn : L.lower (L.next o)
    all_goals try { exact False.elim (hp (ho.trans hn.symm)) }
    all_goals cases incoming <;> simp [chosen,outer,ho,hn] at band ⊢ <;> omega
  · have hpage := of_not_not hp
    rw [if_neg hp]
    by_cases hi : L.increasing o
    · rw [if_pos hi]
      have horder := L.increasing_x hd o hpage hi
      simp only [straight,List.getD_cons_succ,List.getD_cons_zero,Prod.fst,Prod.snd,true_and]
      cases ho : L.lower o
      · have hn : L.lower (L.next o) = false := hpage.symm.trans ho
        cases incoming <;> simp [chosen,ho,hn] at horder ⊢ <;> omega
      · have hn : L.lower (L.next o) = true := hpage.symm.trans ho
        cases incoming <;> simp [chosen,ho,hn] at horder ⊢ <;> omega
    · rw [if_neg hi]
      have hchosen := L.chosen_page o incoming hpage
      simp only [around,List.getD_cons_succ,List.getD_cons_zero,Prod.fst,Prod.snd,true_and,hchosen]
      unfold outer
      split_ifs <;> omega

#print axioms route_first
#print axioms route_last
#print axioms route_length
#print axioms route_departure

end CPGVariableCycleRouting.Layout
