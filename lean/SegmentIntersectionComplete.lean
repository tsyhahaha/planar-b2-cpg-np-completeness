import SegmentIntersection

/-! Completeness of segment intersection tests, including positive-length
overlaps. Integer overlap contains a common unit grid edge. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate
open CPGSegmentDirections

theorem axial_of_properties (a b : Point) (hne : a ≠ b)
    (axis : a.1 = b.1 ∨ a.2 = b.2) : axial (a,b) = true := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,byy⟩
  by_cases hx : ax = bx <;> by_cases hy : ay = byy <;>
    simp_all [axial,Prod.mk.injEq]

theorem overlap_common_direction (s t : Segment)
    (hs : axial s = true) (ht : axial t = true)
    (hit : intersection s t = .overlap) :
    ∃ p d, d ∈ directions s.1 s.2 p ∧ d ∈ directions t.1 t.2 p := by
  have sax := (axial_properties s.1 s.2 hs).2
  have tax := (axial_properties t.1 t.2 ht).2
  rcases s with ⟨⟨ax,ay⟩,⟨bx,byy⟩⟩
  rcases t with ⟨⟨cx,cy⟩,⟨dx,dy⟩⟩
  by_cases h : ay = byy <;> by_cases hh : cy = dy
  · have h₁ : (ay == byy) = true := by simp [h]
    have h₂ : (cy == dy) = true := by simp [hh]
    simp only [intersection,h₁,h₂] at hit
    dsimp only [Id.run,pure] at hit
    split_ifs at hit <;> try contradiction
    have heq : ay = cy := by simpa using (show ¬(ay != cy) = true by assumption)
    refine ⟨(max (min ax bx) (min cx dx),ay),0,?_,?_⟩ <;>
      apply Finset.mem_filter.mpr <;>
      refine ⟨Finset.mem_univ _,?_⟩ <;>
      simp [onBox,step] <;> omega
  · have h₁ : (ay == byy) = true := by simp [h]
    have h₂ : (cy == dy) = false := by simp [hh]
    simp only [intersection,h₁,h₂] at hit
    dsimp only [Id.run,pure] at hit
    split_ifs at hit <;> contradiction
  · have h₁ : (ay == byy) = false := by simp [h]
    have h₂ : (cy == dy) = true := by simp [hh]
    simp only [intersection,h₁,h₂] at hit
    dsimp only [Id.run,pure] at hit
    split_ifs at hit <;> contradiction
  · have hx : ax = bx := sax.resolve_right h
    have hxx : cx = dx := tax.resolve_right hh
    have h₁ : (ay == byy) = false := by simp [h]
    have h₂ : (cy == dy) = false := by simp [hh]
    simp only [intersection,h₁,h₂] at hit
    dsimp only [Id.run,pure] at hit
    split_ifs at hit <;> try contradiction
    have heq : ax = cx := by simpa using (show ¬(ax != cx) = true by assumption)
    refine ⟨(ax,max (min ay byy) (min cy dy)),1,?_,?_⟩ <;>
      apply Finset.mem_filter.mpr <;>
      refine ⟨Finset.mem_univ _,?_⟩ <;>
      simp [onBox,step] <;> omega

theorem intersection_of_single (s t : Segment)
    (hs : axial s = true) (ht : axial t = true) (q : Point)
    (hq : onBox s.1 s.2 q ∧ onBox t.1 t.2 q)
    (single : ∀ p, onBox s.1 s.2 p → onBox t.1 t.2 p → p = q) :
    intersection s t = .point q := by
  cases hit : intersection s t with
  | none => exact False.elim (intersection_none s t hs ht hit q hq)
  | point r =>
    have same := (intersection_point_iff s t hs ht r hit q).mp hq
    exact congrArg Hit.point same.symm
  | overlap =>
    obtain ⟨p,d,hd,he⟩ := overlap_common_direction s t hs ht hit
    have hp := (Finset.mem_filter.mp hd).2
    have hp' := (Finset.mem_filter.mp he).2
    have h₁ := single p hp.1 hp'.1
    have h₂ := single (step p d) hp.2 hp'.2
    exact False.elim (step_ne p d (h₂.trans h₁.symm))

theorem intersection_of_disjoint (s t : Segment)
    (hs : axial s = true) (ht : axial t = true)
    (disjoint : ∀ p, ¬(onBox s.1 s.2 p ∧ onBox t.1 t.2 p)) :
    intersection s t = .none := by
  cases hit : intersection s t with
  | none => rfl
  | point q =>
    exact False.elim (disjoint q ((intersection_point_iff s t hs ht q hit q).mpr rfl))
  | overlap =>
    obtain ⟨p,d,hd,he⟩ := overlap_common_direction s t hs ht hit
    exact False.elim (disjoint p ⟨(Finset.mem_filter.mp hd).2.1,(Finset.mem_filter.mp he).2.1⟩)

#print axioms overlap_common_direction
#print axioms intersection_of_single
#print axioms intersection_of_disjoint

end CPGCoordinateCertificate
