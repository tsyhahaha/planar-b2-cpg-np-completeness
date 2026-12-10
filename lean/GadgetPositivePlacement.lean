import CoordinateTransport
import PositiveAttachment
import ExposedGeometry

/-! Actual translated F52 coordinates in a downward empty window. This
discharges every geometric hypothesis of positive attachment for that window.
Obtaining such a window at an arbitrary free core endpoint by scaling and
choosing one of four orientations remains a separate obligation. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace CPGGadgetPositive

open CPGCoordinateCertificate CPGPolyline CPGPositiveAttachment
open CPGSegmentDirections (onBox)

def tip (e : Point) : Point := (e.1,e.2-2000)

def shift (e : Point) : IncreasingCoordinates :=
  IncreasingCoordinates.affine 1 1 (e.1-106) (e.2-2000) (by decide) (by decide)

def inverse (e p : Point) : Point := (p.1-e.1+106,p.2-e.2+2000)

theorem shift_inverse (e p : Point) : (shift e).point (inverse e p) = p := by
  apply Prod.ext <;> simp [shift,inverse,IncreasingCoordinates.affine,IncreasingCoordinates.point]

noncomputable def gadget (e : Point) : IndexedDrawing (Fin 52) :=
  IndexedDrawing.ofRepresentation
    (checkedRepresentation ((shift e).drawingCheck_map gadget_coordinate_check))

theorem gadget_shape (e : Point) : (gadget e).adj = CPGGadget.adj := gadget_graph_shape

theorem gadget_trace (e p : Point) (w : Fin 52) :
    p ∈ ((gadget e).path w).piece.trace ↔
      inverse e p ∈ ((checkedRepresentation gadget_coordinate_check).path w).piece.trace := by
  have h := (shift e).checked_trace_map gadget_coordinate_check w (inverse e p)
  rw [shift_inverse] at h
  exact h

theorem source_segment_bounds : ∀ w : Fin 52,
    ∀ s ∈ segments (gadgetPaths.getD w.val []),
      -528 ≤ s.1.1 ∧ s.1.1 ≤ 316 ∧ -528 ≤ s.1.2 ∧ s.1.2 ≤ 316 ∧
      -528 ≤ s.2.1 ∧ s.2.1 ≤ 316 ∧ -528 ≤ s.2.2 ∧ s.2.2 ≤ 316 := by decide

theorem source_bounds (w : Fin 52) (p : Point)
    (h : p ∈ ((checkedRepresentation gadget_coordinate_check).path w).piece.trace) :
    -528 ≤ p.1 ∧ p.1 ≤ 316 ∧ -528 ≤ p.2 ∧ p.2 ≤ 316 := by
  obtain ⟨s,hs,hp⟩ := ((drawingWitness gadget_coordinate_check w).trace_iff p).mp h
  have bounds := source_segment_bounds w s hs
  simp only [onBox] at hp
  omega

theorem gadget_bounds (e p : Point) (w : Fin 52)
    (h : p ∈ ((gadget e).path w).piece.trace) :
    e.1-634 ≤ p.1 ∧ p.1 ≤ e.1+210 ∧ e.2-2528 ≤ p.2 ∧ p.2 ≤ e.2-1684 := by
  have b := source_bounds w (inverse e p) ((gadget_trace e p w).mp h)
  simp only [inverse] at b
  omega

theorem root_touch (e : Point) : tip e ∈ ((gadget e).path 0).piece.trace := by
  rw [gadget_trace]
  have hi : inverse e (tip e) = (106,0) := by apply Prod.ext <;> simp [inverse,tip]
  rw [hi]
  exact gadget_exposed_geometry.1

theorem stub_meeting (e p : Point) (w : Fin 52) (hp : onBox e (tip e) p)
    (hq : p ∈ ((gadget e).path w).piece.trace) : w = 0 ∧ p = tip e := by
  have old := (gadget_trace e p w).mp hq
  have hx : p.1 = e.1 := by simp only [onBox,tip,min_self,max_self] at hp; omega
  have hy : e.2-2000 ≤ p.2 := by simp only [onBox,tip,min_self,max_self] at hp; omega
  have ix : (inverse e p).1 = 106 := by simp [inverse,hx]
  have iy : (inverse e p).2 = 0 := by
    have nonneg : 0 ≤ (inverse e p).2 := by simp only [inverse]; omega
    by_contra hn
    exact gadget_exposed_geometry.2.2.2 w (inverse e p) old ix (by omega)
  have hat : inverse e p = (106,0) := Prod.ext ix iy
  have wr : w = 0 := by
    by_contra hw
    rw [hat] at old
    exact gadget_exposed_geometry.2.2.1 w hw old
  refine ⟨wr,Prod.ext hx ?_⟩
  change p.2 = e.2-2000
  simp only [inverse] at iy
  omega

def Window (e p : Point) : Prop :=
  e.1-3000 ≤ p.1 ∧ p.1 ≤ e.1+3000 ∧ e.2-3000 ≤ p.2 ∧ p.2 ≤ e.2

def ClearWindow {V : Type} (R : IndexedDrawing V) (v : V) : Prop :=
  ∀ u p, p ∈ (R.path u).piece.trace → Window (R.path v).piece.finish p →
    u = v ∧ p = (R.path v).piece.finish

noncomputable def placement {V : Type} [DecidableEq V] (R : IndexedDrawing V) (v : V)
    (clear : ClearWindow R v) : Placement R (gadget (R.path v).piece.finish) v 0 where
  tip := tip (R.path v).piece.finish
  distinct := by intro h; have := congrArg Prod.snd h; simp only [tip] at this; omega
  axial := Or.inl rfl
  core_clear := by
    intro u p hp hr
    apply clear u p hr
    simp only [onBox,tip,min_self,max_self] at hp
    dsimp [Window]
    omega
  separate := by
    intro u w p hp hq
    have hb := gadget_bounds (R.path v).piece.finish p w hq
    have hw : Window (R.path v).piece.finish p := by dsimp [Window]; omega
    have he := (clear u p hp hw).2
    have hy := congrArg Prod.snd he
    omega
  gadget_clear := fun w p => stub_meeting (R.path v).piece.finish p w
  root_touch := root_touch (R.path v).piece.finish

theorem gadget_bend_bound (e : Point) (w : Fin 52) :
    ((gadget e).path w).segments ≤ 3 :=
  checkedRepresentation_bend_bound ((shift e).drawingCheck_map gadget_coordinate_check) w

theorem attached_bend_bound {V : Type} [DecidableEq V] (R : IndexedDrawing V) (v : V)
    (clear : ClearWindow R v) (core : ∀ u, (R.path u).segments ≤ 3)
    (target : (R.path v).segments ≤ 2) (u : V ⊕ Fin 52) :
    (((placement R v clear).drawing).path u).segments ≤ 3 :=
  (placement R v clear).bend_bound core target (gadget_bend_bound _) u

#print axioms source_segment_bounds
#print axioms placement
#print axioms attached_bend_bound

end CPGGadgetPositive
