import CoordinateReflection
import IntegerRouteClearance

/-! Interchanging the two integer coordinate axes preserves the checked
path predicate and the quantitative tube/window definitions. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate.AxisSwap
open CPGSegmentDirections CPGIntegerRouteClearance

def point (p : Int × Int) : Int × Int := (p.2,p.1)
def segment (s : Segment) : Segment := (point s.1,point s.2)
def path (p : Path) : Path := p.map point

theorem point_twice (p : Int × Int) : point (point p) = p := rfl
theorem point_injective : Function.Injective point := Function.Involutive.injective point_twice

theorem onBox_map (a b p : Int × Int) : onBox (point a) (point b) p ↔ onBox a b (point p) := by
  simp [point,onBox,and_comm,and_left_comm,and_assoc]

theorem axial_map (s : Segment) (hs : axial s = true) : axial (segment s) = true := by
  obtain ⟨hne,axis⟩ := axial_properties s.1 s.2 hs
  apply axial_of_properties
  · exact fun he => hne (point_injective he)
  · exact axis.elim Or.inr Or.inl

theorem none_map (s t : Segment) (hs : axial s = true) (ht : axial t = true)
    (hit : intersection s t = .none) : intersection (segment s) (segment t) = .none := by
  apply intersection_of_disjoint _ _ (axial_map s hs) (axial_map t ht)
  intro p hp
  exact intersection_none s t hs ht hit (point p)
    ⟨(onBox_map s.1 s.2 p).mp hp.1,(onBox_map t.1 t.2 p).mp hp.2⟩

theorem point_map (s t : Segment) (hs : axial s = true) (ht : axial t = true)
    (q : Int × Int) (hit : intersection s t = .point q) :
    intersection (segment s) (segment t) = .point (point q) := by
  apply intersection_of_single _ _ (axial_map s hs) (axial_map t ht) (point q)
  · have hq := (intersection_point_iff s t hs ht q hit q).mpr rfl
    exact ⟨(onBox_map s.1 s.2 (point q)).mpr hq.1,(onBox_map t.1 t.2 (point q)).mpr hq.2⟩
  · intro p hp hq
    have same := (intersection_point_iff s t hs ht q hit (point p)).mp
      ⟨(onBox_map s.1 s.2 p).mp hp,(onBox_map t.1 t.2 p).mp hq⟩
    exact point_injective same

theorem segments_map (p : Path) : segments (path p) = (segments p).map segment := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simpa [path,segments,segment] using congrArg (List.cons (point a,point b)) ih

theorem trace_map (p : Path) (q : Int × Int) :
    (∃ s ∈ segments (path p), onBox s.1 s.2 q) ↔
    ∃ s ∈ segments p, onBox s.1 s.2 (point q) := by
  rw [segments_map]
  simp only [List.mem_map,exists_exists_and_eq_and,segment,onBox_map]

theorem pathCheck_map (p : Path) (hp : pathCheck p = true) : pathCheck (path p) = true := by
  have hlen : p.length ≤ 4 := by
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact hp.1.1.2
  rcases p with _|⟨a,p⟩
  · simp [pathCheck] at hp
  rcases p with _|⟨b,p⟩
  · simp [pathCheck] at hp
  rcases p with _|⟨c,p⟩
  · exact (pathCheck_two _ _).mpr (axial_map (a,b) ((pathCheck_two a b).mp hp))
  rcases p with _|⟨d,p⟩
  · obtain ⟨hab,hbc,hit⟩ := (pathCheck_three a b c).mp hp
    exact (pathCheck_three _ _ _).mpr
      ⟨axial_map (a,b) hab,axial_map (b,c) hbc,point_map (a,b) (b,c) hab hbc b hit⟩
  rcases p with _|⟨e,p⟩
  · obtain ⟨hab,hbc,hcd,hit,none,hit'⟩ := (pathCheck_four a b c d).mp hp
    exact (pathCheck_four _ _ _ _).mpr
      ⟨axial_map (a,b) hab,axial_map (b,c) hbc,axial_map (c,d) hcd,
        point_map (a,b) (b,c) hab hbc b hit,none_map (a,b) (c,d) hab hcd none,
        point_map (b,c) (c,d) hbc hcd c hit'⟩
  · simp at hlen
    omega

theorem nearPoint_map (S R : Int) (p q : Int × Int) :
    NearPoint S R (point p) (point q) ↔ NearPoint S R p q := by
  simp [NearPoint,point,and_comm,and_left_comm,and_assoc]

theorem tube_map (S R : Int) (a b q : Int × Int) :
    Tube S R (point a) (point b) (point q) ↔ Tube S R a b q := by
  simp [Tube,point,and_comm]

#print axioms point_map
#print axioms pathCheck_map
#print axioms nearPoint_map
#print axioms tube_map

end CPGCoordinateCertificate.AxisSwap
