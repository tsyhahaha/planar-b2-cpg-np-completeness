import OrientedGadgetPlacement
import ScaledFreeWindow

/-! Positive attachment at a free final endpoint, with its orientation inferred
from the actual final segment. The target path must have at most one bend;
other paths may have up to two bends. This is a single-attachment theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGSingleAttachment

open CPGCoordinateCertificate CPGPolyline CPGScaledFreeWindow
open CPGSegmentDirections (onBox)
open CPGOrientedPlacement (Window ClearWindow)

def Incoming (d : Fin 4) (a b : Point) : Prop :=
  match d.val with
  | 0 => a.1 = b.1 ∧ b.2 < a.2
  | 1 => a.2 = b.2 ∧ a.1 < b.1
  | 2 => a.1 = b.1 ∧ a.2 < b.2
  | _ => a.2 = b.2 ∧ b.1 < a.1

theorem incoming_exists (a b : Point) (h : axial (a,b) = true) : ∃ d : Fin 4, Incoming d a b := by
  obtain ⟨ne,ha|ha⟩ := axial_properties a b h
  · by_cases hl : b.2 < a.2
    · exact ⟨0,ha,hl⟩
    · refine ⟨2,ha,?_⟩
      have hy : a.2 ≠ b.2 := fun he => ne (Prod.ext ha he)
      omega
  · by_cases hl : a.1 < b.1
    · exact ⟨1,ha,hl⟩
    · refine ⟨3,ha,?_⟩
      have hx : a.1 ≠ b.1 := fun he => ne (Prod.ext he ha)
      omega

theorem near_segment (d : Fin 4) (a b e p : Point)
    (hp : onBox (scale.point a) (scale.point b) p) (hw : Window d (scale.point e) p) :
    onBox a b e := by
  simp only [onBox,Window,CPGOrientedPlacement.inverse,scale,
    IncreasingCoordinates.affine,IncreasingCoordinates.point,Int.add_zero] at hp hw ⊢
  omega

theorem clear_window {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD v.val []) a b) (d : Fin 4) (incoming : Incoming d a b)
    (free : ∀ w : Fin ps.length, w ≠ v →
      b ∉ ((checkedRepresentation h).path w).piece.trace) : ClearWindow (drawing h) v d := by
  intro u p hp hw
  have ef := finish_eq h v a b he
  rw [ef] at hw
  obtain ⟨s,hs,hseg⟩ := (trace_iff h u p).mp hp
  have old := near_segment d s.1 s.2 b p hseg hw
  have on_old : b ∈ ((checkedRepresentation h).path u).piece.trace :=
    ((drawingWitness h u).trace_iff b).mpr ⟨s,hs,old⟩
  have uv : u = v := by by_contra hn; exact free u hn on_old
  subst u
  have se := last_segment (ps.getD v.val []) a b he (drawing_path h v) s hs old
  rw [se] at hseg
  refine ⟨rfl,?_⟩
  rw [ef]
  apply Prod.ext <;> fin_cases d <;>
    simp only [onBox,Window,CPGOrientedPlacement.inverse,CPGOrientedPlacement.weakSide,
      Incoming,scale,IncreasingCoordinates.affine,IncreasingCoordinates.point,
      Int.add_zero] at hseg hw incoming ⊢ <;> omega

theorem exists_attachment {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) (a b : Point)
    (he : ShortEnd (ps.getD v.val []) a b)
    (free : ∀ w : Fin ps.length, w ≠ v →
      b ∉ ((checkedRepresentation h).path w).piece.trace) :
    ∃ D : IndexedDrawing (Fin ps.length ⊕ Fin 52), D.adj = attachedAdj es v ∧
      ∀ u, (D.path u).segments ≤ 3 := by
  have ax : axial (a,b) = true := by
    have hv := drawing_path h v
    rcases he with he|⟨c,he⟩
    · rw [he,pathCheck_two] at hv
      exact hv
    · rw [he,pathCheck_three] at hv
      exact hv.2.1
  obtain ⟨d,hd⟩ := incoming_exists a b ax
  let P := CPGOrientedPlacement.placement (drawing h) v d (clear_window h v a b he d hd free)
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
        | inr w => exact congrFun (congrFun (CPGOrientedPlacement.gadget_shape d _) u) w
  · exact P.bend_bound (drawing_bend_bound h) (short_bend_bound h v a b he)
      (CPGOrientedPlacement.gadget_bend_bound d _)

#print axioms incoming_exists
#print axioms clear_window
#print axioms exists_attachment

end CPGSingleAttachment
