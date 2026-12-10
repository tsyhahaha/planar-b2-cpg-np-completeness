import CoordinateCertificate
import SegmentDirections
import Mathlib.Tactic.SplitIfs

/-! Soundness of the executable segment intersection routine on axial segments.
An overlap need not be decoded here: the drawing checker rejects that branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate

def HitSpec (s t : Segment) (h : Hit) : Prop :=
  match h with
  | .none => ∀ p, ¬(CPGSegmentDirections.onBox s.1 s.2 p ∧
      CPGSegmentDirections.onBox t.1 t.2 p)
  | .point q => ∀ p, (CPGSegmentDirections.onBox s.1 s.2 p ∧
      CPGSegmentDirections.onBox t.1 t.2 p) ↔ p = q
  | .overlap => True

theorem intersection_sound (s t : Segment)
    (hs : s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)
    (ht : t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) :
    HitSpec s t (intersection s t) := by
  rcases s with ⟨⟨ax,ay⟩,⟨bx,byy⟩⟩
  rcases t with ⟨⟨cx,cy⟩,⟨dx,dy⟩⟩
  by_cases h : ay = byy <;> by_cases hh : cy = dy
  all_goals
    simp [intersection,h,hh]
    split_ifs
    all_goals
      simp_all [HitSpec,onSegment,between,CPGSegmentDirections.onBox,
        Id.run,pure,Prod.mk.injEq]
      all_goals intros; omega

theorem axial_properties (a b : Point) (h : axial (a,b) = true) :
    a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,byy⟩
  by_cases hx : ax = bx <;> by_cases hy : ay = byy <;>
    simp_all [axial,Prod.mk.injEq]

theorem intersection_point_iff (s t : Segment)
    (hs : axial s = true) (ht : axial t = true) (q : Point)
    (hit : intersection s t = .point q) (p : Point) :
    (CPGSegmentDirections.onBox s.1 s.2 p ∧ CPGSegmentDirections.onBox t.1 t.2 p) ↔ p = q := by
  have h := intersection_sound s t (axial_properties s.1 s.2 hs).2
    (axial_properties t.1 t.2 ht).2
  rw [hit] at h
  exact h p

theorem intersection_none (s t : Segment)
    (hs : axial s = true) (ht : axial t = true)
    (hit : intersection s t = .none) (p : Point) :
    ¬(CPGSegmentDirections.onBox s.1 s.2 p ∧ CPGSegmentDirections.onBox t.1 t.2 p) := by
  have h := intersection_sound s t (axial_properties s.1 s.2 hs).2
    (axial_properties t.1 t.2 ht).2
  rw [hit] at h
  exact h p

theorem nonoverlap_directions_disjoint (s t : Segment)
    (hs : axial s = true) (ht : axial t = true)
    (safe : intersection s t ≠ .overlap) (p : Point) :
    Disjoint (CPGSegmentDirections.directions s.1 s.2 p)
      (CPGSegmentDirections.directions t.1 t.2 p) := by
  apply CPGSegmentDirections.directions_disjoint_of_single_contact
  intro u v hu1 hu2 hv1 hv2
  cases hit : intersection s t with
  | none => exact False.elim (intersection_none s t hs ht hit u ⟨hu1,hu2⟩)
  | point q =>
      exact ((intersection_point_iff s t hs ht q hit u).mp ⟨hu1,hu2⟩).trans
        ((intersection_point_iff s t hs ht q hit v).mp ⟨hv1,hv2⟩).symm
  | overlap => exact False.elim (safe hit)

#print axioms intersection_sound
#print axioms nonoverlap_directions_disjoint

end CPGCoordinateCertificate
