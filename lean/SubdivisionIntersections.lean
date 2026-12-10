import FiveSegmentSubdivision

/-! Segment contacts after a first-segment subdivision: ordered pieces
have only their common boundary, and inherited contacts remain exact. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGRouteSubdivision
open CPGCoordinateCertificate CPGSegmentDirections CPGCoreTemplatePorts CPGRoutePerturbation

theorem step_adjacent (d : Fin 4) (a : Int × Int) {t u v : Int}
    (htu : t < u) (huv : u < v) :
    intersection (step d a t,step d a u) (step d a u,step d a v) = .point (step d a u) := by
  apply intersection_of_single _ _ (step_axial d a (by omega)) (step_axial d a (by omega))
  · simp [onBox]
  · intro q hq hr
    fin_cases d <;> simp only [step,onBox] at hq hr ⊢
    all_goals apply Prod.ext <;> dsimp <;> omega

theorem step_disjoint (d : Fin 4) (a : Int × Int) {t u v w : Int}
    (htu : t < u) (huv : u < v) (hvw : v < w) :
    intersection (step d a t,step d a u) (step d a v,step d a w) = .none := by
  apply intersection_of_disjoint _ _ (step_axial d a (by omega)) (step_axial d a (by omega))
  rintro q ⟨hq,hr⟩
  fin_cases d <;> simp only [step,onBox] at hq hr <;> omega

theorem early_piece_excludes_finish (d : Fin 4) (a b : Int × Int) (hd : outward d a b)
    {t u : Int} (htu : t ≤ u) (hu : u < distance a b) : ¬onBox (step d a t) (step d a u) b := by
  rw [finish_eq_step d a b hd,step_interval]
  intro h
  have hmax : max t u = u := max_eq_right htu
  omega

theorem early_piece_next_none (d : Fin 4) (a b c : Int × Int)
    (hd : outward d a b) (hab : axial (a,b) = true) (hbc : axial (b,c) = true)
    (hi : intersection (a,b) (b,c) = .point b) {t u : Int}
    (ht : 0 ≤ t) (htu : t < u) (hu : u < distance a b) :
    intersection (step d a t,step d a u) (b,c) = .none := by
  apply intersection_of_disjoint _ _ (step_axial d a (by omega)) hbc
  rintro q ⟨hq,hr⟩
  have hp := step_segment_subset d a b hd ht (by omega) (by omega) (by omega) q hq
  have he := (intersection_point_iff _ _ hab hbc b hi q).mp ⟨hp,hr⟩
  exact early_piece_excludes_finish d a b hd (by omega) hu (he ▸ hq)

theorem final_piece_next_point (d : Fin 4) (a b c : Int × Int)
    (hd : outward d a b) (hab : axial (a,b) = true) (hbc : axial (b,c) = true)
    (hi : intersection (a,b) (b,c) = .point b) {t : Int}
    (ht : 0 ≤ t) (hu : t < distance a b) :
    intersection (step d a t,b) (b,c) = .point b := by
  apply intersection_of_single _ _ (final_piece_axial d a b hd hu) hbc
  · simp [onBox]
  · intro q hq hr
    have hp := box_trans a b _ b q (step_on_segment d a b hd ht (by omega)) (by simp [onBox]) hq
    exact (intersection_point_iff _ _ hab hbc b hi q).mp ⟨hp,hr⟩

theorem subpiece_far_none (a b c e x y : Int × Int)
    (hab : axial (a,b) = true) (hce : axial (c,e) = true) (hxy : axial (x,y) = true)
    (hi : intersection (a,b) (c,e) = .none) (hx : onBox a b x) (hy : onBox a b y) :
    intersection (x,y) (c,e) = .none := by
  apply intersection_of_disjoint _ _ hxy hce
  rintro q ⟨hq,hr⟩
  exact intersection_none _ _ hab hce hi q ⟨box_trans a b x y q hx hy hq,hr⟩

#print axioms step_adjacent
#print axioms step_disjoint
#print axioms early_piece_next_none
#print axioms final_piece_next_point
#print axioms subpiece_far_none

end CPGRouteSubdivision
