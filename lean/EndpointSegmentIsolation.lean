import IntegerWindowIsolation
import FiveSegmentSubdivision

/-! In a checked short path only its first/last segment contains the
corresponding endpoint. After integer scaling, all other segment tubes miss
that endpoint's node window. -/

set_option autoImplicit false

namespace CPGEndpointSegmentIsolation
open CPGCoordinateCertificate CPGSegmentDirections CPGIntegerRouteClearance CPGRouteSubdivision

theorem checked_length (p : Path) (hp : pathCheck p = true) : 2 ≤ p.length ∧ p.length ≤ 4 := by
  simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact hp.1.1

theorem start_segment_only (p : Path) (hp : pathCheck p = true) (s : Segment)
    (hs : s ∈ segments p) (hq : onBox s.1 s.2 (p.headD (0,0))) :
    s = (p.headD (0,0),p.getD 1 (0,0)) := by
  have hl := checked_length p hp
  rcases short_list_cases p hl.1 hl.2 with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  · simpa [segments] using hs
  · obtain ⟨hab,hbc,hit⟩ := (pathCheck_three a b c).mp hp
    simp only [segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · rfl
    · exact False.elim ((axial_properties a b hab).1
        ((intersection_point_iff (a,b) (b,c) hab hbc b hit a).mp ⟨by simp [onBox],hq⟩))
  · obtain ⟨hab,hbc,hcd,hit,hn,_⟩ := (pathCheck_four a b c d).mp hp
    simp only [segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · rfl
    · exact False.elim ((axial_properties a b hab).1
        ((intersection_point_iff (a,b) (b,c) hab hbc b hit a).mp ⟨by simp [onBox],hq⟩))
    · exact False.elim (intersection_none (a,b) (c,d) hab hcd hn a ⟨by simp [onBox],hq⟩)

theorem finish_segment_only (p : Path) (hp : pathCheck p = true) (s : Segment)
    (hs : s ∈ segments p) (hq : onBox s.1 s.2 (p.getLastD (0,0))) :
    s = (p.getD (p.length-2) (0,0),p.getLastD (0,0)) := by
  have hl := checked_length p hp
  rcases short_list_cases p hl.1 hl.2 with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  · simpa [segments] using hs
  · obtain ⟨hab,hbc,hit⟩ := (pathCheck_three a b c).mp hp
    simp only [segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · exact False.elim ((axial_properties b c hbc).1
        ((intersection_point_iff (a,b) (b,c) hab hbc b hit c).mp ⟨hq,by simp [onBox]⟩).symm)
    · rfl
  · obtain ⟨hab,hbc,hcd,_,hn,hit⟩ := (pathCheck_four a b c d).mp hp
    simp only [segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact False.elim (intersection_none (a,b) (c,d) hab hcd hn d ⟨hq,by simp [onBox]⟩)
    · exact False.elim ((axial_properties c d hcd).1
        ((intersection_point_iff (b,c) (c,d) hbc hcd c hit d).mp ⟨hq,by simp [onBox]⟩).symm)
    · rfl

theorem tube_at_start {K R : Int} (hR : 0 ≤ R) (hK : 2*R < K)
    (p : Path) (hp : pathCheck p = true) (s : Segment) (hs : s ∈ segments p) (q : Int × Int)
    (ht : Tube K R s.1 s.2 q) (hq : NearPoint K R (p.headD (0,0)) q) :
    s = (p.headD (0,0),p.getD 1 (0,0)) :=
  start_segment_only p hp s hs (tube_nearPoint_original hR hK s.1 s.2 _ q ht hq)

theorem tube_at_finish {K R : Int} (hR : 0 ≤ R) (hK : 2*R < K)
    (p : Path) (hp : pathCheck p = true) (s : Segment) (hs : s ∈ segments p) (q : Int × Int)
    (ht : Tube K R s.1 s.2 q) (hq : NearPoint K R (p.getLastD (0,0)) q) :
    s = (p.getD (p.length-2) (0,0),p.getLastD (0,0)) :=
  finish_segment_only p hp s hs (tube_nearPoint_original hR hK s.1 s.2 _ q ht hq)

#print axioms start_segment_only
#print axioms finish_segment_only
#print axioms tube_at_start
#print axioms tube_at_finish

end CPGEndpointSegmentIsolation
