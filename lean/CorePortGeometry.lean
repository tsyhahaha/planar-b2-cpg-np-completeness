import ExposedGeometry

/-! Finite checks for free final endpoints and clear finite port-exit segments,
with their geometric interpretation. -/

set_option autoImplicit false

namespace CPGCorePortGeometry

open CPGCoordinateCertificate CPGPolyline
open CPGSegmentDirections (onBox)

def lastFree (ps : List Path) (v : Nat) : Bool :=
  let p := (ps.getD v []).getLastD (0,0)
  (List.range ps.length).all (fun w =>
    w == v || !(segments (ps.getD w [])).any (onSegment p))

def exitCheck (ps : List Path) (v : Nat) (p q : Point) : Bool :=
  axial (p,q) && (List.range ps.length).all (fun w =>
    (segments (ps.getD w [])).all (fun s =>
      match intersection (p,q) s with
      | .none => true
      | .point x => decide (w = v ∧ x = p)
      | .overlap => false))

theorem lastFree_sound {ps : List Path} {es : List (Nat × Nat)}
    (valid : drawingCheck ps es = true) (v : Fin ps.length) (h : lastFree ps v.val = true)
    (w : Fin ps.length) (hne : w ≠ v) :
    ((checkedRepresentation valid).path v).endpoint true ∉
      ((checkedRepresentation valid).path w).piece.trace := by
  change (drawingWitness valid v).grid.piece.finish ∉ (drawingWitness valid w).grid.piece.trace
  rw [(drawingWitness valid v).finish_eq]
  intro hon
  obtain ⟨s,hs,hp⟩ := ((drawingWitness valid w).trace_iff _).mp hon
  have hw := List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt)
  have ne : w.val ≠ v.val := fun he => hne (Fin.ext he)
  have yes : (segments (ps.getD w.val [])).any
      (onSegment ((ps.getD v.val []).getLastD (0,0))) = true :=
    List.any_eq_true.mpr ⟨s,hs,(onSegment_iff _ _).mpr hp⟩
  simp only [yes,Bool.not_true,Bool.or_false,beq_iff_eq] at hw
  exact ne hw

theorem exitCheck_sound {ps : List Path} {es : List (Nat × Nat)}
    (valid : drawingCheck ps es = true) (v : Nat) (p q : Point)
    (h : exitCheck ps v p q = true) (w : Fin ps.length) (x : Point)
    (hx : onBox p q x) (hw : x ∈ ((checkedRepresentation valid).path w).piece.trace) :
    w.val = v ∧ x = p := by
  simp only [exitCheck,Bool.and_eq_true] at h
  obtain ⟨s,hs,hsx⟩ := ((drawingWitness valid w).trace_iff x).mp hw
  have hit := List.all_eq_true.mp (List.all_eq_true.mp h.2 w.val (List.mem_range.mpr w.isLt)) s hs
  have sax := pathCheck_axial (drawing_path valid w) s hs
  cases hi : intersection (p,q) s with
  | none => exact False.elim (intersection_none _ _ h.1 sax hi x ⟨hx,hsx⟩)
  | overlap => simp [hi] at hit
  | point y =>
      have hy : w.val = v ∧ y = p := by simpa only [hi,decide_eq_true_eq] using hit
      exact ⟨hy.1,((intersection_point_iff _ _ h.1 sax y hi x).mp ⟨hx,hsx⟩).trans hy.2⟩

#print axioms lastFree_sound
#print axioms exitCheck_sound

end CPGCorePortGeometry
