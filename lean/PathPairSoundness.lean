import PathConstruction

/-! Boolean pair validation implies the geometric contact conditions. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate

open CPGSegmentDirections CPGPolyline

theorem pathCheck_axial {p : Path} (h : pathCheck p = true) :
    ∀ s ∈ segments p, axial s = true := by
  simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact h.1.2

theorem pairSafe_segment {p q : Path} (h : pairSafe p q = true)
    (s t : Segment) (hs : s ∈ segments p) (ht : t ∈ segments q) :
    intersection s t ≠ .overlap ∧
      ∀ x, intersection s t = .point x → x ∈ ends p ++ ends q := by
  simp only [pairSafe,List.all_eq_true] at h
  have safe := h s hs t ht
  cases hit : intersection s t <;> simp_all

theorem PathWitness.ends_iff {p : Path} (W : PathWitness p) (x : Point) :
    x ∈ ends p ↔ ∃ b, x = W.grid.endpoint b := by
  rw [W.grid.endpoint_iff,W.start_eq,W.finish_eq]
  simp [ends]

theorem pair_contact_iff {p q : Path} (P : PathWitness p) (Q : PathWitness q)
    (hp : pathCheck p = true) (hq : pathCheck q = true)
    (safe : pairSafe p q = true) :
    contact p q = true ↔ ∃ x, x ∈ P.grid.piece.trace ∧ x ∈ Q.grid.piece.trace := by
  simp only [contact,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨s,hs,t,ht,hnone⟩
    have sax := pathCheck_axial hp s hs
    have tax := pathCheck_axial hq t ht
    have no_overlap := (pairSafe_segment safe s t hs ht).1
    cases hit : intersection s t with
    | none => exact False.elim (hnone hit)
    | overlap => exact False.elim (no_overlap hit)
    | point x =>
        have hon := (intersection_point_iff s t sax tax x hit x).mpr rfl
        exact ⟨x,(P.trace_iff x).mpr ⟨s,hs,hon.1⟩,(Q.trace_iff x).mpr ⟨t,ht,hon.2⟩⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨s,hs,hsx⟩ := (P.trace_iff x).mp hx
    obtain ⟨t,ht,htx⟩ := (Q.trace_iff x).mp hy
    refine ⟨s,hs,t,ht,?_⟩
    intro hnone
    exact intersection_none s t (pathCheck_axial hp s hs) (pathCheck_axial hq t ht)
      hnone x ⟨hsx,htx⟩

theorem pair_directions_disjoint {p q : Path} (P : PathWitness p) (Q : PathWitness q)
    (hp : pathCheck p = true) (hq : pathCheck q = true)
    (safe : pairSafe p q = true) (x : Point) :
    Disjoint (P.grid.piece.dirs x) (Q.grid.piece.dirs x) := by
  apply Finset.disjoint_left.mpr
  intro d hd he
  obtain ⟨s,hs,hsd⟩ := P.direction_source x d hd
  obtain ⟨t,ht,htd⟩ := Q.direction_source x d he
  have h := nonoverlap_directions_disjoint s t (pathCheck_axial hp s hs)
    (pathCheck_axial hq t ht) (pairSafe_segment safe s t hs ht).1 x
  exact Finset.disjoint_left.mp h hsd htd

theorem pair_touch_only {p q : Path} (P : PathWitness p) (Q : PathWitness q)
    (hp : pathCheck p = true) (hq : pathCheck q = true)
    (safe : pairSafe p q = true) (x : Point)
    (hx : x ∈ P.grid.piece.trace) (hy : x ∈ Q.grid.piece.trace) :
    (∃ b, x = P.grid.endpoint b) ∨ (∃ b, x = Q.grid.endpoint b) := by
  obtain ⟨s,hs,hsx⟩ := (P.trace_iff x).mp hx
  obtain ⟨t,ht,htx⟩ := (Q.trace_iff x).mp hy
  have sax := pathCheck_axial hp s hs
  have tax := pathCheck_axial hq t ht
  have good := pairSafe_segment safe s t hs ht
  have hends : x ∈ ends p ++ ends q := by
    cases hit : intersection s t with
    | none => exact False.elim (intersection_none s t sax tax hit x ⟨hsx,htx⟩)
    | overlap => exact False.elim (good.1 hit)
    | point y =>
        have eq := (intersection_point_iff s t sax tax y hit x).mp ⟨hsx,htx⟩
        simpa [eq] using good.2 y hit
  rcases List.mem_append.mp hends with h|h
  · exact Or.inl ((P.ends_iff x).mp h)
  · exact Or.inr ((Q.ends_iff x).mp h)

#print axioms pair_contact_iff
#print axioms pair_directions_disjoint
#print axioms pair_touch_only

end CPGCoordinateCertificate
