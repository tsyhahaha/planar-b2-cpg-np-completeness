import HorizontalRouteForms

/-! Every point of the actual adjusted route lies in a thickened scaled
original segment. This covers the short middle leg of a straight-route dogleg. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths CPGSegmentDirections

theorem midpoint_dogleg_box (a b q : Int × Int)
    (h : Trace (around a.1 ((a.1+b.1)/2) b.1 a.2 b.2) q) : onBox a b q := by
  have hm := midpoint_between a.1 b.1
  have hp := (around_trace a.1 ((a.1+b.1)/2) b.1 a.2 b.2 q).mp h
  rcases hp with hp|hp|hp <;> unfold onBox <;> omega

namespace Form

theorem adjusted_corridor (f : Form) {K R : Int} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (a b : Int × Int) (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b)
    (q : Int × Int) (hq : Trace (f.adjusted K a b) q) : Corridor K R f.points q := by
  cases f with
  | line x t y =>
      have hbox : onBox a b q := by
        by_cases hy : a.2 = b.2
        · have h := (straight_trace a.1 b.1 a.2 q).mp (by simpa only [adjusted,if_pos hy] using hq)
          simp only [onBox]
          omega
        · exact midpoint_dogleg_box a b q (by simpa only [adjusted,if_neg hy] using hq)
      exact ⟨((x,y),(t,y)),by simp [points,straight,segments],
        perturbed_segment_in_tube hK (x,y) (t,y) a b q ha hb hbox⟩
  | corner x t y z =>
      have hm : NearPoint K R (t,y) (b.1,a.2) := ⟨hb.1,hb.2.1,ha.2.2.1,ha.2.2.2⟩
      obtain ⟨s,hs,hq⟩ := hq
      simp [adjusted,elbow,segments] at hs
      rcases hs with rfl|rfl
      · exact ⟨((x,y),(t,y)),by simp [points,elbow,segments],
          perturbed_segment_in_tube hK (x,y) (t,y) a (b.1,a.2) q ha hm hq⟩
      · exact ⟨((t,y),(t,z)),by simp [points,elbow,segments],
          perturbed_segment_in_tube hK (t,y) (t,z) (b.1,a.2) b q hm hb hq⟩
  | detour x u t y z =>
      have hu : NearCoordinate K R u (K*u) := exact_near hR
      have hm : NearPoint K R (u,y) (K*u,a.2) := ⟨hu.1,hu.2,ha.2.2.1,ha.2.2.2⟩
      have hn : NearPoint K R (u,z) (K*u,b.2) := ⟨hu.1,hu.2,hb.2.2.1,hb.2.2.2⟩
      obtain ⟨s,hs,hq⟩ := hq
      simp [adjusted,around,segments] at hs
      rcases hs with rfl|rfl|rfl
      · exact ⟨((x,y),(u,y)),by simp [points,around,segments],
          perturbed_segment_in_tube hK (x,y) (u,y) a (K*u,a.2) q ha hm hq⟩
      · exact ⟨((u,y),(u,z)),by simp [points,around,segments],
          perturbed_segment_in_tube hK (u,y) (u,z) (K*u,a.2) (K*u,b.2) q hm hn hq⟩
      · exact ⟨((u,z),(t,z)),by simp [points,around,segments],
          perturbed_segment_in_tube hK (u,z) (t,z) (K*u,b.2) b q hn hb hq⟩

#print axioms adjusted_corridor

end Form
end CPGRoutePerturbation
