import GadgetPositivePlacement

/-! A free downward endpoint of a one-bend certificate has an empty attachment
window after explicit integral scaling. Other paths may already have two bends.
This discharges the empty-window premise in one orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGScaledFreeWindow

open CPGCoordinateCertificate CPGPolyline
open CPGSegmentDirections (onBox)
open CPGGadgetPositive (Window ClearWindow)

def scale : IncreasingCoordinates :=
  IncreasingCoordinates.affine 10000 10000 0 0 (by decide) (by decide)

def ShortEnd (p : Path) (a b : Point) : Prop := p = [a,b] ∨ ∃ c, p = [c,a,b]

noncomputable def drawing {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : IndexedDrawing (Fin ps.length) :=
  IndexedDrawing.ofRepresentation
    ((checkedRepresentation (scale.drawingCheck_map h)).restrict
      (fun u : Fin ps.length => ⟨u.val,by simpa using u.isLt⟩)
      (by
        intro u v he
        apply Fin.ext
        exact congrArg (fun z : Fin (ps.map scale.path).length => z.val) he))

theorem trace_iff {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (u : Fin ps.length) (p : Point) :
    p ∈ ((drawing h).path u).piece.trace ↔
      ∃ s ∈ segments (ps.getD u.val []), onBox (scale.point s.1) (scale.point s.2) p := by
  change p ∈ (drawingWitness (scale.drawingCheck_map h)
    ⟨u.val,by simpa using u.isLt⟩).grid.piece.trace ↔ _
  rw [(drawingWitness (scale.drawingCheck_map h) ⟨u.val,by simpa using u.isLt⟩).trace_iff,
    scale.path_getD,scale.segments_map]
  simp only [List.mem_map,exists_exists_and_eq_and,IncreasingCoordinates.segment]

theorem finish_eq {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (u : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD u.val []) a b) :
    ((drawing h).path u).piece.finish = scale.point b := by
  change (drawingWitness (scale.drawingCheck_map h)
    ⟨u.val,by simpa using u.isLt⟩).grid.piece.finish = _
  rw [(drawingWitness (scale.drawingCheck_map h) ⟨u.val,by simpa using u.isLt⟩).finish_eq,
    scale.path_getD]
  rcases he with he|⟨c,he⟩ <;> rw [he] <;>
    simp only [IncreasingCoordinates.path,List.map_cons,List.map_nil,
      List.getLastD_cons,List.getLastD_nil]

theorem near_segment (a b e p : Point)
    (on : onBox (scale.point a) (scale.point b) p) (near : Window (scale.point e) p) :
    onBox a b e := by
  simp only [onBox,Window,scale,IncreasingCoordinates.affine,IncreasingCoordinates.point,
    Int.add_zero] at on near ⊢
  omega

theorem last_segment (p : Path) (a b : Point) (he : ShortEnd p a b)
    (valid : pathCheck p = true) (s : Segment) (hs : s ∈ segments p)
    (hb : onBox s.1 s.2 b) : s = (a,b) := by
  rcases he with rfl|⟨c,rfl⟩
  · simpa [segments] using hs
  · rw [pathCheck_three] at valid
    simp only [segments,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,
      List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs|hs
    · subst s
      have eq := (intersection_point_iff (c,a) (a,b) valid.1 valid.2.1 a valid.2.2 b).mp
        ⟨hb,by simp [onBox]⟩
      exact False.elim ((axial_properties a b valid.2.1).1 eq.symm)
    · exact hs

theorem clear_window {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD v.val []) a b) (vertical : a.1 = b.1) (down : b.2 < a.2)
    (free : ∀ w : Fin ps.length, w ≠ v →
      b ∉ ((checkedRepresentation h).path w).piece.trace) : ClearWindow (drawing h) v := by
  intro u p hp hw
  have ef := finish_eq h v a b he
  rw [ef] at hw
  obtain ⟨s,hs,hseg⟩ := (trace_iff h u p).mp hp
  have old := near_segment s.1 s.2 b p hseg hw
  have on_old : b ∈ ((checkedRepresentation h).path u).piece.trace :=
    ((drawingWitness h u).trace_iff b).mpr ⟨s,hs,old⟩
  have uv : u = v := by by_contra hn; exact free u hn on_old
  subst u
  have se := last_segment (ps.getD v.val []) a b he (drawing_path h v) s hs old
  rw [se] at hseg
  refine ⟨rfl,?_⟩
  rw [ef]
  apply Prod.ext
  · simp only [onBox,Window,scale,IncreasingCoordinates.affine,IncreasingCoordinates.point,
      Int.add_zero,vertical,min_self,max_self] at hseg hw ⊢
    omega
  · simp only [onBox,Window,scale,IncreasingCoordinates.affine,IncreasingCoordinates.point,
      Int.add_zero,vertical,min_self,max_self] at hseg hw ⊢
    omega

#print axioms near_segment
#print axioms clear_window

theorem drawing_shape {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : (drawing h).adj = drawingAdj ps.length es := by
  funext u v
  simp [drawing,IndexedDrawing.ofRepresentation,Representation.restrict,
    checkedRepresentation,drawingAdj,Fin.ext_iff]

theorem drawing_bend_bound {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (u : Fin ps.length) :
    ((drawing h).path u).segments ≤ 3 :=
  checkedRepresentation_bend_bound (scale.drawingCheck_map h) ⟨u.val,by simpa using u.isLt⟩

theorem short_bend_bound {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (u : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD u.val []) a b) : ((drawing h).path u).segments ≤ 2 := by
  have count := (drawingWitness (scale.drawingCheck_map h)
    ⟨u.val,by simpa using u.isLt⟩).count_eq
  change ((drawing h).path u).segments+1 =
    ((ps.map scale.path).getD u.val []).length at count
  rw [scale.path_getD] at count
  simp only [IncreasingCoordinates.path,List.length_map] at count
  rcases he with he|⟨c,he⟩ <;> rw [he] at count <;> simp only [List.length_cons,List.length_nil] at count <;> omega

def attachedAdj {n : Nat} (es : List (Nat × Nat)) (v : Fin n) :
    (Fin n ⊕ Fin 52) → (Fin n ⊕ Fin 52) → Bool
  | .inl u, .inl w => drawingAdj n es u w
  | .inr u, .inr w => CPGGadget.adj u w
  | .inl u, .inr w => decide (u = v ∧ w = 0)
  | .inr w, .inl u => decide (u = v ∧ w = 0)

/-- Actual positive attachment, with every clearance hypothesis discharged.
The only orientation assumption is a downward final segment of the designated
one-bend core path. -/
theorem exists_attachment {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD v.val []) a b) (vertical : a.1 = b.1) (down : b.2 < a.2)
    (free : ∀ w : Fin ps.length, w ≠ v →
      b ∉ ((checkedRepresentation h).path w).piece.trace) :
    ∃ D : IndexedDrawing (Fin ps.length ⊕ Fin 52), D.adj = attachedAdj es v ∧
      ∀ u, (D.path u).segments ≤ 3 := by
  let P := CPGGadgetPositive.placement (drawing h) v (clear_window h v a b he vertical down free)
  refine ⟨P.drawing,?_,?_⟩
  · funext u w
    cases u with
    | inl u =>
        cases w with
        | inl w => exact congrFun (congrFun (drawing_shape h) u) w
        | inr w => rfl
    | inr u =>
        cases w with
        | inl w => rfl
        | inr w => exact congrFun (congrFun (CPGGadgetPositive.gadget_shape _) u) w
  · exact P.bend_bound (drawing_bend_bound h) (short_bend_bound h v a b he)
      (CPGGadgetPositive.gadget_bend_bound _)

#print axioms exists_attachment

end CPGScaledFreeWindow
