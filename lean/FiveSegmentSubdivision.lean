import AxialWalk

/-! A fixed five-segment refinement of every checked route whose first
segment has length at least 1000. Only that first segment is subdivided; short
middle segments are preserved. This is not yet the five internal B1 paths. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGRouteSubdivision
open CPGCoordinateCertificate CPGSegmentDirections CPGCoreTemplatePorts CPGRoutePerturbation
open CPGVariableCyclePaths

theorem short_list_cases (p : Path) (hlo : 2 ≤ p.length) (hhi : p.length ≤ 4) :
    (∃ a b, p = [a,b]) ∨ (∃ a b c, p = [a,b,c]) ∨ (∃ a b c e, p = [a,b,c,e]) := by
  rcases p with _|⟨a,p⟩
  · simp at hlo
  rcases p with _|⟨b,p⟩
  · simp at hlo
  rcases p with _|⟨c,p⟩
  · exact Or.inl ⟨a,b,rfl⟩
  rcases p with _|⟨e,p⟩
  · exact Or.inr (Or.inl ⟨a,b,c,rfl⟩)
  rcases p with _|⟨f,p⟩
  · exact Or.inr (Or.inr ⟨a,b,c,e,rfl⟩)
  · simp at hhi; omega

def five (p : Path) (d : Fin 4) : Path :=
  match p with
  | [a,b] => [a,step d a 100,step d a 200,step d a 300,step d a 400,b]
  | [a,b,c] => [a,step d a 100,step d a 200,step d a 300,b,c]
  | [a,b,c,e] => [a,step d a 100,step d a 200,b,c,e]
  | _ => p

theorem five_endpoints (p : Path) (d : Fin 4) (hlo : 2 ≤ p.length) (hhi : p.length ≤ 4) :
    (five p d).length = 6 ∧ (five p d).headD (0,0) = p.headD (0,0) ∧
    (five p d).getLastD (0,0) = p.getLastD (0,0) := by
  rcases short_list_cases p hlo hhi with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,e,rfl⟩ <;> simp [five]

theorem five_segments (p : Path) (d : Fin 4) (hlo : 2 ≤ p.length) (hhi : p.length ≤ 4) :
    (segments (five p d)).length = 5 := by
  rcases short_list_cases p hlo hhi with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,e,rfl⟩ <;> rfl

theorem five_axial (p : Path) (d : Fin 4) (hp : pathCheck p = true)
    (hd : outward d (p.headD (0,0)) (p.getD 1 (0,0)))
    (hlen : 1000 ≤ distance (p.headD (0,0)) (p.getD 1 (0,0))) :
    (segments (five p d)).all axial = true := by
  have hlength : 2 ≤ p.length ∧ p.length ≤ 4 := by
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact hp.1.1
  rcases short_list_cases p hlength.1 hlength.2 with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,e,rfl⟩
  all_goals simp only [List.headD_cons,List.getD_cons_succ,List.getD_cons_zero] at hd hlen
  all_goals have h01 := initial_piece_axial d a (t := 100) (by decide)
  all_goals have h12 := step_axial d a (t := 100) (u := 200) (by decide)
  all_goals have h23 := step_axial d a (t := 200) (u := 300) (by decide)
  all_goals have h34 := step_axial d a (t := 300) (u := 400) (by decide)
  all_goals have h2b := final_piece_axial d a b hd (t := 200) (by omega)
  all_goals have h3b := final_piece_axial d a b hd (t := 300) (by omega)
  all_goals have h4b := final_piece_axial d a b hd (t := 400) (by omega)
  · simp [five,segments,h01,h12,h23,h34,h4b]
  · have hbc := ((pathCheck_three a b c).mp hp).2.1
    simp [five,segments,h01,h12,h23,h3b,hbc]
  · have hh := (pathCheck_four a b c e).mp hp
    simp [five,segments,h01,h12,h2b,hh.2.1,hh.2.2.1]

theorem five_trace_subset (p : Path) (d : Fin 4) (hlo : 2 ≤ p.length) (hhi : p.length ≤ 4)
    (hd : outward d (p.headD (0,0)) (p.getD 1 (0,0)))
    (hlen : 1000 ≤ distance (p.headD (0,0)) (p.getD 1 (0,0)))
    (q : Int × Int) (hq : Trace (five p d) q) : Trace p q := by
  rcases short_list_cases p hlo hhi with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,e,rfl⟩
  all_goals simp only [List.headD_cons,List.getD_cons_succ,List.getD_cons_zero] at hd hlen
  all_goals obtain ⟨s,hs,hq⟩ := hq
  all_goals simp only [five,segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,
    List.mem_cons,List.not_mem_nil,or_false] at hs
  all_goals rcases hs with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact ⟨(b,c),by simp [segments],hq⟩
    | exact ⟨(c,e),by simp [segments],hq⟩
    | refine ⟨(a,b),by simp [segments],box_trans a b _ _ q ?_ ?_ hq⟩
  all_goals solve
    | simp [onBox]
    | exact step_on_segment d a b hd (by decide) (by omega)

#print axioms five_endpoints
#print axioms five_segments
#print axioms five_axial
#print axioms five_trace_subset

end CPGRouteSubdivision
