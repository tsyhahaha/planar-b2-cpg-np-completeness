import DrawingSoundness

/-! The exposed-point certificate also has geometric meaning: it is private
to the root path, and its entire upward ray is free of the drawing. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate

open CPGSegmentDirections CPGPolyline

theorem onSegment_iff (x : Point) (s : Segment) :
    onSegment x s = true ↔ onBox s.1 s.2 x := by
  simp [onSegment,between,onBox,and_assoc]

theorem ray_hit_of_on (x p : Point) (s : Segment)
    (on : onBox s.1 s.2 x) (same : x.1 = p.1) (above : p.2 < x.2) :
    meetsUpwardRay p s = true := by
  simp only [onBox] at on
  simp only [meetsUpwardRay,between,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem getD_mem_paths (ps : List Path) (v : Fin ps.length) : ps.getD v.val [] ∈ ps := by
  rw [List.getD_eq_getElem _ _ v.isLt]
  exact List.getElem_mem _

theorem exposed_ray_empty {ps : List Path} {v : Nat} {p : Point}
    (h : exposedPoint ps v p = true) (w : Fin ps.length)
    (W : PathWitness (ps.getD w.val [])) (x : Point)
    (hx : x ∈ W.grid.piece.trace) (same : x.1 = p.1) (above : p.2 < x.2) : False := by
  simp only [exposedPoint,Bool.and_eq_true] at h
  have empty := List.all_eq_true.mp h.2 _ (getD_mem_paths ps w)
  obtain ⟨s,hs,hon⟩ := (W.trace_iff x).mp hx
  have yes : (segments (ps.getD w.val [])).any (meetsUpwardRay p) = true :=
    List.any_eq_true.mpr ⟨s,hs,ray_hit_of_on x p s hon same above⟩
  rw [yes] at empty
  contradiction

theorem exposed_point_private {ps : List Path} {p : Point}
    (v : Fin ps.length) (h : exposedPoint ps v.val p = true) (w : Fin ps.length)
    (hne : w ≠ v) (W : PathWitness (ps.getD w.val [])) :
    p ∉ W.grid.piece.trace := by
  intro hon
  simp only [exposedPoint,Bool.and_eq_true] at h
  have check := List.all_eq_true.mp h.1.2 w.val (List.mem_range.mpr w.isLt)
  have neval : w.val ≠ v.val := fun e => hne (Fin.ext e)
  have empty : (segments (ps.getD w.val [])).any (onSegment p) = false := by
    simpa [neval] using check
  obtain ⟨s,hs,hon⟩ := (W.trace_iff p).mp hon
  have yes : (segments (ps.getD w.val [])).any (onSegment p) = true :=
    List.any_eq_true.mpr ⟨s,hs,(onSegment_iff p s).mpr hon⟩
  rw [empty] at yes
  contradiction

theorem gadget_exposed_geometry :
    let R : Representation 52 := checkedRepresentation gadget_coordinate_check
    (106,0) ∈ (R.path 0).piece.trace ∧
    (∀ b, (106,0) ≠ (R.path 0).endpoint b) ∧
    (∀ w, w ≠ 0 → (106,0) ∉ (R.path w).piece.trace) ∧
    (∀ w x, x ∈ (R.path w).piece.trace → x.1 = 106 → 0 < x.2 → False) := by
  let W : (v : Fin 52) → PathWitness (gadgetPaths.getD v.val []) :=
    drawingWitness gadget_coordinate_check
  change (106,0) ∈ (W 0).grid.piece.trace ∧
    (∀ b, (106,0) ≠ (W 0).grid.endpoint b) ∧
    (∀ w, w ≠ 0 → (106,0) ∉ (W w).grid.piece.trace) ∧
    (∀ w x, x ∈ (W w).grid.piece.trace → x.1 = 106 → 0 < x.2 → False)
  refine ⟨?_,?_,?_,?_⟩
  · apply ((W 0).trace_iff (106,0)).mpr
    refine ⟨((-212,0),(268,0)),?_,?_⟩ <;> decide
  · intro b
    cases b
    · change (106,0) ≠ (W 0).grid.piece.start
      rw [(W 0).start_eq]
      decide
    · change (106,0) ≠ (W 0).grid.piece.finish
      rw [(W 0).finish_eq]
      decide
  · intro w hne
    exact exposed_point_private (ps := gadgetPaths) (0 : Fin 52)
      gadget_exposed_point w hne (W w)
  · intro w x hx same above
    exact exposed_ray_empty gadget_exposed_point w (W w) x hx same above

#print axioms exposed_point_private
#print axioms exposed_ray_empty
#print axioms gadget_exposed_geometry

end CPGCoordinateCertificate
