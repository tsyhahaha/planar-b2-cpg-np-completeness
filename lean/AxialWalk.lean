import OrientedRouteDirections

/-! Integer subdivision along an oriented axial segment. The parameter is
the actual travelled grid distance, so fixed interior cuts require no rounding. -/

set_option autoImplicit false

namespace CPGRouteSubdivision
open CPGCoreTemplatePorts CPGCoordinateCertificate CPGSegmentDirections CPGRoutePerturbation

def step (d : Fin 4) (a : Int × Int) (t : Int) : Int × Int :=
  match d.val with
  | 0 => (a.1,a.2-t)
  | 1 => (a.1+t,a.2)
  | 2 => (a.1,a.2+t)
  | _ => (a.1-t,a.2)

theorem step_zero (d : Fin 4) (a : Int × Int) : step d a 0 = a := by
  fin_cases d <;> simp [step]

theorem step_injective (d : Fin 4) (a : Int × Int) : Function.Injective (step d a) := by
  intro t u he
  fin_cases d <;> simp [step,Prod.mk.injEq] at he <;> omega

theorem finish_eq_step (d : Fin 4) (a b : Int × Int) (h : outward d a b) :
    b = step d a (distance a b) := by
  fin_cases d <;> simp only [outward] at h
  all_goals apply Prod.ext <;> simp only [step,distance]
  all_goals rcases h with ⟨he,hl⟩; rw [he] <;> simp only [sub_self,abs_zero,zero_add,add_zero]
  all_goals first | omega | (rw [abs_of_nonneg (by omega)]; omega) | (rw [abs_of_nonpos (by omega)]; omega)

theorem step_axial (d : Fin 4) (a : Int × Int) {t u : Int} (h : t ≠ u) :
    axial (step d a t,step d a u) = true := by
  apply axial_of_properties
  · exact fun he => h (step_injective d a he)
  · fin_cases d <;> simp [step]

theorem step_interval (d : Fin 4) (a : Int × Int) (t u v : Int) :
    onBox (step d a t) (step d a u) (step d a v) ↔ min t u ≤ v ∧ v ≤ max t u := by
  fin_cases d <;> simp only [step,onBox,min_self,max_self,le_refl,true_and,and_true]
  all_goals constructor <;> intro h <;> omega

theorem box_trans (a b c d q : Int × Int) (hc : onBox a b c) (hd : onBox a b d)
    (hq : onBox c d q) : onBox a b q := by
  simp only [onBox] at hc hd hq ⊢
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem step_on_segment (d : Fin 4) (a b : Int × Int) (hd : outward d a b)
    {t : Int} (ht : 0 ≤ t) (htb : t ≤ distance a b) : onBox a b (step d a t) := by
  have he := finish_eq_step d a b hd
  have hlen : 0 ≤ distance a b := by unfold distance; positivity
  have h := (step_interval d a 0 (distance a b) t).mpr (by simpa [min_eq_left hlen,max_eq_right hlen] using And.intro ht htb)
  simpa only [step_zero,←he] using h

theorem step_segment_subset (d : Fin 4) (a b : Int × Int) (hd : outward d a b)
    {t u : Int} (ht : 0 ≤ t) (hu : 0 ≤ u) (htb : t ≤ distance a b) (hub : u ≤ distance a b)
    (q : Int × Int) (hq : onBox (step d a t) (step d a u) q) : onBox a b q :=
  box_trans a b _ _ q (step_on_segment d a b hd ht htb) (step_on_segment d a b hd hu hub) hq

theorem initial_piece_axial (d : Fin 4) (a : Int × Int) {t : Int} (ht : 0 < t) :
    axial (a,step d a t) = true := by
  simpa only [step_zero] using step_axial d a (t := 0) (u := t) (by omega)

theorem final_piece_axial (d : Fin 4) (a b : Int × Int) (hd : outward d a b)
    {t : Int} (ht : t < distance a b) : axial (step d a t,b) = true := by
  have h := step_axial d a (t := t) (u := distance a b) (by omega)
  simpa only [←finish_eq_step d a b hd] using h

#print axioms finish_eq_step
#print axioms step_interval
#print axioms step_segment_subset
#print axioms final_piece_axial

end CPGRouteSubdivision
