import IntegerRouteClearance
import VariableCyclePaths

/-! Arithmetic and convexity facts used by an explicit endpoint-perturbed
route constructor. Integer separation gives a numerical gap after scaling. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGSegmentDirections CPGIntegerRouteClearance CPGCoordinateCertificate CPGVariableCyclePaths

abbrev NearCoordinate (K R x a : Int) : Prop := NearInterval K R x x a

theorem coordinate_gap {K R x y a b : Int} (hK : 0 ≤ K) (hxy : x < y)
    (ha : NearCoordinate K R x a) (hb : NearCoordinate K R y b) : K-2*R ≤ b-a := by
  have hstep : x+1 ≤ y := by omega
  have hmul := mul_le_mul_of_nonneg_left hstep hK
  unfold NearCoordinate NearInterval at ha hb
  nlinarith

theorem coordinate_order {K R x y a b : Int} (hR : 0 ≤ R) (hK : 2*R < K) (hne : x ≠ y)
    (ha : NearCoordinate K R x a) (hb : NearCoordinate K R y b) :
    (a < b ↔ x < y) ∧ a ≠ b := by
  have hpos : 0 ≤ K := by omega
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have hgap := coordinate_gap hpos hxy ha hb
    exact ⟨⟨fun _ => hxy,fun _ => by omega⟩,by omega⟩
  · have hgap := coordinate_gap hpos hyx hb ha
    exact ⟨⟨fun h => by omega,fun h => by omega⟩,by omega⟩

theorem exact_near {K R x : Int} (hR : 0 ≤ R) : NearCoordinate K R x (K*x) := by
  unfold NearCoordinate NearInterval
  constructor <;> omega

theorem midpoint_between (a b : Int) : min a b ≤ (a+b)/2 ∧ (a+b)/2 ≤ max a b := by omega

theorem midpoint_strict {a b : Int} (h : 2 ≤ |b-a|) :
    min a b < (a+b)/2 ∧ (a+b)/2 < max a b := by
  rw [le_abs] at h
  rcases h with h|h <;> omega

theorem midpoint_separated {K R x y a b : Int} (hR : 0 ≤ R) (hK : 2*R+2 ≤ K)
    (hne : x ≠ y) (ha : NearCoordinate K R x a) (hb : NearCoordinate K R y b) :
    min a b < (a+b)/2 ∧ (a+b)/2 < max a b := by
  apply midpoint_strict
  have hpos : 0 ≤ K := by omega
  rw [le_abs]
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have h := coordinate_gap hpos hxy ha hb
    exact Or.inl (by omega)
  · have h := coordinate_gap hpos hyx hb ha
    exact Or.inr (by omega)

theorem nearPoint_in_tube {K R : Int} (hK : 0 ≤ K) (a b p q : Int × Int)
    (hp : onBox a b p) (hq : NearPoint K R p q) : Tube K R a b q := by
  have h1 := mul_le_mul_of_nonneg_left hp.1 hK
  have h2 := mul_le_mul_of_nonneg_left hp.2.1 hK
  have h3 := mul_le_mul_of_nonneg_left hp.2.2.1 hK
  have h4 := mul_le_mul_of_nonneg_left hp.2.2.2 hK
  unfold Tube NearInterval
  exact ⟨⟨by linarith [hq.1],by linarith [hq.2.1]⟩,
    ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩⟩

theorem tube_convex {K R : Int} (a b p q r : Int × Int)
    (hp : Tube K R a b p) (hq : Tube K R a b q) (hr : onBox p q r) : Tube K R a b r := by
  unfold Tube NearInterval at hp hq ⊢
  unfold onBox at hr
  constructor <;> constructor <;> omega

theorem perturbed_segment_in_tube {K R : Int} (hK : 0 ≤ K) (a b p q r : Int × Int)
    (hp : NearPoint K R a p) (hq : NearPoint K R b q) (hr : onBox p q r) : Tube K R a b r :=
  tube_convex a b p q r (nearPoint_in_tube hK a b a p (by simp [onBox]) hp)
    (nearPoint_in_tube hK a b b q (by simp [onBox]) hq) hr

theorem tube_unit_neighborhood {K R : Int} (a b p q : Int × Int)
    (hp : Tube K R a b p) (hq : NearPoint 1 1 p q) : Tube K (R+1) a b q := by
  unfold Tube NearInterval at hp ⊢
  simp only [NearPoint,Int.one_mul] at hq
  constructor <;> constructor <;> omega

def Corridor (K R : Int) (p : Path) (q : Int × Int) : Prop :=
  ∃ s ∈ segments p, Tube K R s.1 s.2 q

#print axioms coordinate_gap
#print axioms midpoint_separated
#print axioms perturbed_segment_in_tube
#print axioms tube_unit_neighborhood

end CPGRoutePerturbation
