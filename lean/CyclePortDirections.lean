import CycleRouteEndpoints
import CoreTemplatePorts

/-! The actual first and final segment directions, in the local template's
south/east/north/west convention. The third implication port is unused but
gets a distinct direction so the three-port template table applies. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths CPGCoreTemplatePorts

variable {no nv : Nat}

def departureDirection (L : Layout no nv) (o : Fin no) (incoming : Bool) : Fin 4 :=
  if L.lower (L.chosen o incoming) == incoming then 1 else 3

def arrivalDirection (L : Layout no nv) (o : Fin no) (incoming : Bool) : Fin 4 :=
  if L.lower o ≠ L.lower (L.next o) then
    if L.lower (L.chosen o incoming) then 0 else 2
  else if L.increasing o then
    if L.lower o == incoming then 3 else 1
  else if L.lower o == incoming then 1 else 3

def clauseDirections (L : Layout no nv) (o : Fin no) (k : Fin 3) : Fin 4 :=
  if k = 2 then (if L.lower o ≠ L.lower (L.next o) then 1 else 0)
  else L.arrivalDirection o (decide (k = 1))

theorem route_departure_outward (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o : Fin no) (incoming : Bool) :
    outward (L.departureDirection o incoming) (L.copyPoint (L.chosen o incoming))
      ((L.route M o incoming).getD 1 (0,0)) := by
  have h := L.route_departure hm hb hd o incoming
  unfold departureDirection
  split_ifs with hdir
  · change L.y (L.chosen o incoming) = ((L.route M o incoming).getD 1 (0,0)).2 ∧
      2*L.x (L.chosen o incoming) < ((L.route M o incoming).getD 1 (0,0)).1
    exact ⟨h.1.symm,by simpa [hdir] using h.2⟩
  · change L.y (L.chosen o incoming) = ((L.route M o incoming).getD 1 (0,0)).2 ∧
      ((L.route M o incoming).getD 1 (0,0)).1 < 2*L.x (L.chosen o incoming)
    exact ⟨h.1.symm,by simpa [hdir] using h.2⟩

theorem route_arrival_outward (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hd : L.Distinct) (o : Fin no) (incoming : Bool) :
    outward (L.arrivalDirection o incoming) (L.clausePoint M o)
      ((L.route M o incoming).getD ((L.route M o incoming).length-2) (0,0)) := by
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · cases ho : L.lower o <;> cases hn : L.lower (L.next o)
    all_goals try { exact False.elim (hp (ho.trans hn.symm)) }
    all_goals cases incoming <;>
      simp [arrivalDirection,route,clausePoint,elbow,chosen,y,outward,ho,hn]
  · have hpage := of_not_not hp
    by_cases hi : L.increasing o
    · have horder := L.increasing_x hd o hpage hi
      cases ho : L.lower o
      all_goals have hn := hpage.symm.trans ho
      all_goals cases incoming <;>
        simp [arrivalDirection,route,clausePoint,hi,straight,chosen,y,outward,ho,hn] at horder ⊢ <;> omega
    · cases ho : L.lower o
      all_goals have hn := hpage.symm.trans ho
      all_goals cases incoming <;>
        simp [arrivalDirection,route,clausePoint,hi,around,chosen,y,outward,outer,ho,hn] <;> omega

theorem clauseDirections_injective (L : Layout no nv) (o : Fin no) :
    Function.Injective (L.clauseDirections o) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> cases ho : L.lower o <;> cases hn : L.lower (L.next o)
  all_goals by_cases hi : L.increasing o <;>
    simp_all [clauseDirections,arrivalDirection,chosen]

theorem clauseDirections_actual (L : Layout no nv) (o : Fin no) (incoming : Bool) :
    L.clauseDirections o (if incoming then 1 else 0) = L.arrivalDirection o incoming := by
  cases incoming <;> simp [clauseDirections]

#print axioms route_departure_outward
#print axioms route_arrival_outward
#print axioms clauseDirections_injective
#print axioms clauseDirections_actual

end CPGVariableCycleRouting.Layout
