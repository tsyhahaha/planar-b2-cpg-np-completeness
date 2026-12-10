import OrientedGadgetCertificate
import GadgetPositivePlacement

/-! Actual F52 placement in any of the four outward attachment windows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace CPGOrientedPlacement

open CPGCoordinateCertificate CPGPolyline CPGPositiveAttachment
open CPGSegmentDirections (onBox)
open CPGOrientedGadget (strictSide)

noncomputable def localDrawing (d : Fin 4) : IndexedDrawing (Fin 52) :=
  IndexedDrawing.ofRepresentation (checkedRepresentation (CPGOrientedGadget.coordinates_valid d))

theorem local_bounds (d : Fin 4) (w : Fin 52) (p : Point)
    (hp : p ∈ ((localDrawing d).path w).piece.trace) : CPGOrientedGadget.bounds d p := by
  obtain ⟨s,hs,hseg⟩ := ((drawingWitness (CPGOrientedGadget.coordinates_valid d) w).trace_iff p).mp hp
  have hb := CPGOrientedGadget.coordinate_bounds d w s hs
  fin_cases d <;> simp only [CPGOrientedGadget.bounds,strictSide,onBox] at hb hseg ⊢ <;> omega

theorem local_root (d : Fin 4) :
    CPGOrientedGadget.tip d ∈ ((localDrawing d).path 0).piece.trace := by
  obtain ⟨s,hs,hp⟩ := List.any_eq_true.mp (CPGOrientedGadget.root_touch d)
  exact ((drawingWitness (CPGOrientedGadget.coordinates_valid d) (0 : Fin 52)).trace_iff _).mpr
    ⟨s,hs,(onSegment_iff _ _).mp hp⟩

theorem local_stub (d : Fin 4) (w : Fin 52) (p : Point)
    (hp : onBox (0,0) (CPGOrientedGadget.tip d) p)
    (hq : p ∈ ((localDrawing d).path w).piece.trace) :
    w = 0 ∧ p = CPGOrientedGadget.tip d := by
  obtain ⟨s,hs,hq⟩ := ((drawingWitness (CPGOrientedGadget.coordinates_valid d) w).trace_iff p).mp hq
  have ax : axial ((0,0),CPGOrientedGadget.tip d) = true := by
    have h : ∀ d : Fin 4, axial ((0,0),CPGOrientedGadget.tip d) = true := by decide
    exact h d
  have ay := pathCheck_axial (drawing_path (CPGOrientedGadget.coordinates_valid d) w) s hs
  rcases CPGOrientedGadget.stub_intersections d w s hs with no|⟨wr,hit⟩
  · exact False.elim (intersection_none _ _ ax ay no p ⟨hp,hq⟩)
  · exact ⟨wr,(intersection_point_iff _ _ ax ay _ hit p).mp ⟨hp,hq⟩⟩

def shift (e : Point) : IncreasingCoordinates :=
  IncreasingCoordinates.affine 1 1 e.1 e.2 (by decide) (by decide)

def inverse (e p : Point) : Point := (p.1-e.1,p.2-e.2)
def tip (d : Fin 4) (e : Point) : Point := (shift e).point (CPGOrientedGadget.tip d)

theorem shift_inverse (e p : Point) : (shift e).point (inverse e p) = p := by
  apply Prod.ext <;> simp [shift,inverse,IncreasingCoordinates.affine,IncreasingCoordinates.point]

theorem shift_zero (e : Point) : (shift e).point (0,0) = e := by
  apply Prod.ext <;> simp [shift,IncreasingCoordinates.affine,IncreasingCoordinates.point]

noncomputable def gadget (d : Fin 4) (e : Point) : IndexedDrawing (Fin 52) :=
  IndexedDrawing.ofRepresentation
    (checkedRepresentation ((shift e).drawingCheck_map (CPGOrientedGadget.coordinates_valid d)))

theorem gadget_trace (d : Fin 4) (e p : Point) (w : Fin 52) :
    p ∈ ((gadget d e).path w).piece.trace ↔
      inverse e p ∈ ((localDrawing d).path w).piece.trace := by
  have h := (shift e).checked_trace_map (CPGOrientedGadget.coordinates_valid d) w (inverse e p)
  rw [shift_inverse] at h
  exact h

theorem tip_inverse (d : Fin 4) (e : Point) : inverse e (tip d e) = CPGOrientedGadget.tip d := by
  apply Prod.ext <;> simp [inverse,tip,shift,IncreasingCoordinates.affine,IncreasingCoordinates.point]

theorem gadget_root (d : Fin 4) (e : Point) : tip d e ∈ ((gadget d e).path 0).piece.trace := by
  rw [gadget_trace,tip_inverse]
  exact local_root d

theorem gadget_stub (d : Fin 4) (e p : Point) (w : Fin 52)
    (hp : onBox e (tip d e) p) (hq : p ∈ ((gadget d e).path w).piece.trace) :
    w = 0 ∧ p = tip d e := by
  have translated : onBox (0,0) (CPGOrientedGadget.tip d) (inverse e p) :=
    ((shift e).onBox_map _ _ _).mp (by simpa only [shift_zero,shift_inverse,tip] using hp)
  obtain ⟨wr,he⟩ := local_stub d w (inverse e p) translated ((gadget_trace d e p w).mp hq)
  refine ⟨wr,?_⟩
  have same := congrArg (shift e).point he
  rw [shift_inverse] at same
  exact same

def weakSide (d : Fin 4) (p : Point) : Prop :=
  match d.val with
  | 0 => p.2 ≤ 0
  | 1 => 0 ≤ p.1
  | 2 => 0 ≤ p.2
  | _ => p.1 ≤ 0

def Window (d : Fin 4) (e p : Point) : Prop :=
  -3000 ≤ (inverse e p).1 ∧ (inverse e p).1 ≤ 3000 ∧
  -3000 ≤ (inverse e p).2 ∧ (inverse e p).2 ≤ 3000 ∧ weakSide d (inverse e p)

def ClearWindow {V : Type} (R : IndexedDrawing V) (v : V) (d : Fin 4) : Prop :=
  ∀ u p, p ∈ (R.path u).piece.trace → Window d (R.path v).piece.finish p →
    u = v ∧ p = (R.path v).piece.finish

theorem strict_to_window (d : Fin 4) (e p : Point) (h : CPGOrientedGadget.bounds d (inverse e p)) :
    Window d e p := by
  fin_cases d <;> simp only [CPGOrientedGadget.bounds,Window,weakSide,strictSide] at h ⊢ <;> omega

theorem strict_not_zero (d : Fin 4) : ¬strictSide d (0,0) := by fin_cases d <;> decide

theorem stub_window (d : Fin 4) (e p : Point) (hp : onBox e (tip d e) p) : Window d e p := by
  fin_cases d <;>
    simp only [onBox,tip,shift,IncreasingCoordinates.affine,IncreasingCoordinates.point,
      CPGOrientedGadget.tip,CPGOrientedGadget.rotate,Window,inverse,weakSide] at hp ⊢ <;> omega

noncomputable def placement {V : Type} [DecidableEq V] (R : IndexedDrawing V) (v : V)
    (d : Fin 4) (clear : ClearWindow R v d) : Placement R (gadget d (R.path v).piece.finish) v 0 where
  tip := tip d (R.path v).piece.finish
  distinct := by
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    fin_cases d <;>
      simp only [tip,shift,IncreasingCoordinates.affine,IncreasingCoordinates.point,
        CPGOrientedGadget.tip,CPGOrientedGadget.rotate] at h1 h2 <;> omega
  axial := by
    fin_cases d <;>
      simp [tip,shift,IncreasingCoordinates.affine,IncreasingCoordinates.point,
        CPGOrientedGadget.tip,CPGOrientedGadget.rotate]
  core_clear := fun u p hp hr => clear u p hr (stub_window d _ p hp)
  separate := by
    intro u w p hp hq
    have hb := local_bounds d w (inverse (R.path v).piece.finish p)
      ((gadget_trace d _ p w).mp hq)
    have he := (clear u p hp (strict_to_window d _ p hb)).2
    have hz : inverse (R.path v).piece.finish p = (0,0) := by rw [he]; simp [inverse]
    exact strict_not_zero d (by simpa only [hz] using hb.2.2.2.2)
  gadget_clear := fun w p => gadget_stub d (R.path v).piece.finish p w
  root_touch := gadget_root d (R.path v).piece.finish

theorem gadget_shape (d : Fin 4) (e : Point) : (gadget d e).adj = CPGGadget.adj := gadget_graph_shape

theorem gadget_bend_bound (d : Fin 4) (e : Point) (w : Fin 52) :
    ((gadget d e).path w).segments ≤ 3 :=
  checkedRepresentation_bend_bound ((shift e).drawingCheck_map (CPGOrientedGadget.coordinates_valid d)) w

#print axioms local_bounds
#print axioms local_stub
#print axioms placement

end CPGOrientedPlacement
