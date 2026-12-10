import SubdivisionIntersections

/-! Exact pairwise intersections of the five subdivided segments. Adjacent
segments meet only at their common vertex; all other pairs are disjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGRouteSubdivision
open CPGCoordinateCertificate CPGSegmentDirections CPGCoreTemplatePorts CPGRoutePerturbation

theorem start_adjacent (d : Fin 4) (a : Int × Int) {u v : Int} (hu : 0 < u) (hv : u < v) :
    intersection (a,step d a u) (step d a u,step d a v) = .point (step d a u) := by
  simpa only [step_zero] using step_adjacent d a (t := 0) hu hv

theorem start_disjoint (d : Fin 4) (a : Int × Int) {u v w : Int}
    (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    intersection (a,step d a u) (step d a v,step d a w) = .none := by
  simpa only [step_zero] using step_disjoint d a (t := 0) hu huv hvw

theorem initial_piece_next_none (d : Fin 4) (a b c : Int × Int)
    (hd : outward d a b) (hab : axial (a,b) = true) (hbc : axial (b,c) = true)
    (hi : intersection (a,b) (b,c) = .point b) {u : Int}
    (hu : 0 < u) (hub : u < distance a b) :
    intersection (a,step d a u) (b,c) = .none := by
  simpa only [step_zero] using early_piece_next_none d a b c hd hab hbc hi (t := 0) (by decide) hu hub

theorem five_pair_intersections (p : Path) (d : Fin 4) (hp : pathCheck p = true)
    (hd : outward d (p.headD (0,0)) (p.getD 1 (0,0)))
    (hlen : 1000 ≤ distance (p.headD (0,0)) (p.getD 1 (0,0)))
    (i j : Fin 5) (hij : i.val < j.val) :
    intersection ((segments (five p d)).getD i.val ((0,0),(0,0)))
      ((segments (five p d)).getD j.val ((0,0),(0,0))) =
      if j.val = i.val+1 then .point ((five p d).getD j.val (0,0)) else .none := by
  have hlength : 2 ≤ p.length ∧ p.length ≤ 4 := by
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact hp.1.1
  rcases short_list_cases p hlength.1 hlength.2 with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,e,rfl⟩
  all_goals simp only [List.headD_cons,List.getD_cons_succ,List.getD_cons_zero] at hd hlen
  all_goals have he := finish_eq_step d a b hd
  all_goals first
    | obtain ⟨hab,hbc,hce,hi,hn,hj⟩ := (pathCheck_four _ _ _ _).mp hp
    | obtain ⟨hab,hbc,hi⟩ := (pathCheck_three _ _ _).mp hp
    | have hab := (pathCheck_two _ _).mp hp
  all_goals fin_cases i <;> fin_cases j
  all_goals norm_num at hij
  all_goals norm_num [five,segments]
  all_goals solve
    | exact hj
    | (apply final_piece_next_point d a b c hd hab hbc hi <;> omega)
    | (apply early_piece_next_none d a b c hd hab hbc hi <;> omega)
    | (apply initial_piece_next_none d a b c hd hab hbc hi <;> omega)
    | (apply step_adjacent <;> omega)
    | (apply start_adjacent <;> omega)
    | (apply step_disjoint <;> omega)
    | (apply start_disjoint <;> omega)
    | (rw [he]; first
        | (apply step_adjacent <;> omega)
        | (apply step_disjoint <;> omega)
        | (apply start_disjoint <;> omega))
    | (apply subpiece_far_none a b c e _ _ hab hce ?_ hn ?_ ?_
       all_goals solve
         | (apply initial_piece_axial <;> omega)
         | (apply step_axial <;> omega)
         | (apply final_piece_axial d a b hd <;> omega)
         | simp [onBox]
         | (apply step_on_segment d a b hd <;> omega))

#print axioms five_pair_intersections

end CPGRouteSubdivision
