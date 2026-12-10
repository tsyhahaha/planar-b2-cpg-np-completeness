import AttachmentFamily
import SingleAttachment

/-! Simultaneous positive attachment from a concrete core coordinate
certificate. All local separation conditions are consequences of one common
integer scaling and distinct free endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGAllAttachments

open CPGCoordinateCertificate CPGPolyline CPGScaledFreeWindow

def Square (e p : Point) : Prop :=
  e.1-3000 ≤ p.1 ∧ p.1 ≤ e.1+3000 ∧ e.2-3000 ≤ p.2 ∧ p.2 ≤ e.2+3000

theorem scaled_squares (a b p : Point) (ha : Square (scale.point a) p)
    (hb : Square (scale.point b) p) : a = b := by
  apply Prod.ext <;>
    simp only [Square,scale,IncreasingCoordinates.affine,IncreasingCoordinates.point,
      Int.add_zero] at ha hb <;> omega

structure Endpoints {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (S : Type) where
  target : S → Fin ps.length
  injective : Function.Injective target
  previous : S → Point
  last : S → Point
  short : ∀ i, ShortEnd (ps.getD (target i).val []) (previous i) (last i)
  free : ∀ i w, w ≠ target i → last i ∉ ((checkedRepresentation h).path w).piece.trace

namespace Endpoints

variable {ps : List Path} {es : List (Nat × Nat)} {h : drawingCheck ps es = true}
variable {S : Type} [DecidableEq S] (E : Endpoints h S)

theorem source_finish (i : S) :
    ((checkedRepresentation h).path (E.target i)).piece.finish = E.last i := by
  change (drawingWitness h (E.target i)).grid.piece.finish = _
  rw [(drawingWitness h (E.target i)).finish_eq]
  rcases E.short i with he|⟨c,he⟩ <;> rw [he] <;>
    simp only [List.getLastD_cons,List.getLastD_nil]

theorem last_injective : Function.Injective E.last := by
  intro i j he
  by_contra hn
  have ne : E.target j ≠ E.target i := fun ht => hn (E.injective ht).symm
  have on : E.last i ∈ ((checkedRepresentation h).path (E.target j)).piece.trace := by
    rw [he,←E.source_finish j]
    exact ((checkedRepresentation h).path (E.target j)).piece.finish_mem
  exact E.free i (E.target j) ne on

theorem final_axial (i : S) : axial (E.previous i,E.last i) = true := by
  have hp := drawing_path h (E.target i)
  rcases E.short i with he|⟨c,he⟩
  · rw [he,pathCheck_two] at hp
    exact hp
  · rw [he,pathCheck_three] at hp
    exact hp.2.1

noncomputable def direction (i : S) : Fin 4 :=
  Classical.choose (CPGSingleAttachment.incoming_exists (E.previous i) (E.last i) (E.final_axial i))

theorem direction_spec (i : S) : CPGSingleAttachment.Incoming (E.direction i) (E.previous i) (E.last i) :=
  Classical.choose_spec (CPGSingleAttachment.incoming_exists _ _ (E.final_axial i))

noncomputable def place (i : S) := CPGOrientedPlacement.placement (drawing h) (E.target i) (E.direction i)
  (CPGSingleAttachment.clear_window h (E.target i) (E.previous i) (E.last i)
    (E.short i) (E.direction i) (E.direction_spec i) (E.free i))

theorem support_square (i : S) (p : Point)
    (hp : p ∈ (E.place i).stub.trace ∨
      ∃ w, p ∈ ((CPGOrientedPlacement.gadget (E.direction i)
        ((drawing h).path (E.target i)).piece.finish).path w).piece.trace) :
    Square (scale.point (E.last i)) p := by
  have endeq := finish_eq h (E.target i) (E.previous i) (E.last i) (E.short i)
  rcases hp with hp|⟨w,hp⟩
  · have hw := CPGOrientedPlacement.stub_window (E.direction i)
      ((drawing h).path (E.target i)).piece.finish p hp
    rw [endeq] at hw
    simp only [CPGOrientedPlacement.Window,CPGOrientedPlacement.inverse,Square] at hw ⊢
    omega
  · have hb := CPGOrientedPlacement.local_bounds (E.direction i) w
      (CPGOrientedPlacement.inverse ((drawing h).path (E.target i)).piece.finish p)
      ((CPGOrientedPlacement.gadget_trace (E.direction i) _ p w).mp hp)
    rw [endeq] at hb
    simp only [CPGOrientedGadget.bounds,CPGOrientedPlacement.inverse,Square] at hb ⊢
    omega

noncomputable def family : CPGAttachmentFamily.Family (S := S) (drawing h) (0 : Fin 52) where
  target := E.target
  injective := E.injective
  gadget := fun i => CPGOrientedPlacement.gadget (E.direction i)
    ((drawing h).path (E.target i)).piece.finish
  place := E.place
  separated := by
    intro i j hn p hi hj
    exact hn (E.last_injective (scaled_squares (E.last i) (E.last j) p
      (E.support_square i p hi) (E.support_square j p hj)))

def graph : (Fin ps.length ⊕ (S × Fin 52)) → (Fin ps.length ⊕ (S × Fin 52)) → Bool
  | .inl u, .inl w => drawingAdj ps.length es u w
  | .inr (i,u), .inr (j,w) => if i = j then CPGGadget.adj u w else false
  | .inl u, .inr (i,w) => decide (u = E.target i ∧ w = 0)
  | .inr (i,w), .inl u => decide (u = E.target i ∧ w = 0)

theorem exists_all_attachments :
    ∃ D : IndexedDrawing (Fin ps.length ⊕ (S × Fin 52)), D.adj = E.graph ∧
      ∀ u, (D.path u).segments ≤ 3 := by
  refine ⟨E.family.drawing,?_,?_⟩
  · funext u w
    cases u with
    | inl u =>
        cases w with
        | inl w => exact congrFun (congrFun (drawing_shape h) u) w
        | inr iw => rfl
    | inr iu =>
        cases w with
        | inl w => rfl
        | inr jw =>
            change (if iu.1 = jw.1 then
              (CPGOrientedPlacement.gadget (E.direction iu.1) _).adj iu.2 jw.2 else false) = _
            rw [CPGOrientedPlacement.gadget_shape]
            rfl
  · exact E.family.bend_bound (drawing_bend_bound h)
      (fun i => short_bend_bound h (E.target i) (E.previous i) (E.last i) (E.short i))
      (fun i => CPGOrientedPlacement.gadget_bend_bound (E.direction i) _)

#print axioms last_injective
#print axioms family
#print axioms exists_all_attachments

end Endpoints
end CPGAllAttachments
