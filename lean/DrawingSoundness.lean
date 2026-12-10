import PathPairSoundness
import GadgetRootForcing
import Mathlib.Data.List.GetD

/-! A successful finite drawing certificate constructs a geometric B2-CPG
representation. Applied below to the exact proposed 52-vertex gadget. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CPGCoordinateCertificate

open CPGPolyline

def drawingAdj (n : Nat) (es : List (Nat × Nat)) (v w : Fin n) : Bool :=
  if v = w then false else es.contains (min v.val w.val,max v.val w.val)

theorem drawing_path {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) :
    pathCheck (ps.getD v.val []) = true := by
  simp only [drawingCheck,Bool.and_eq_true] at h
  apply List.all_eq_true.mp h.1
  rw [List.getD_eq_getElem _ _ v.isLt]
  exact List.getElem_mem _

theorem drawing_pair {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v w : Fin ps.length) (hv : v.val < w.val) :
    pairSafe (ps.getD v.val []) (ps.getD w.val []) = true ∧
      contact (ps.getD v.val []) (ps.getD w.val []) = es.contains (v.val,w.val) := by
  simp only [drawingCheck,Bool.and_eq_true,List.all_eq_true] at h
  have pair := h.2 v.val (List.mem_range.mpr v.isLt) w.val (List.mem_range.mpr w.isLt)
  simpa [hv] using pair

noncomputable def drawingWitness {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) : PathWitness (ps.getD v.val []) :=
  Classical.choice (pathCheck_sound _ (drawing_path h v))

noncomputable def checkedRepresentation {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : Representation ps.length where
  path := fun v => (drawingWitness h v).grid
  adj := drawingAdj ps.length es
  no_loop := by intro v; simp [drawingAdj]
  adjacency := by
    intro v w hne
    by_cases hlt : v.val < w.val
    · have pair := drawing_pair h v w hlt
      simp only [drawingAdj,if_neg hne,min_eq_left hlt.le,max_eq_right hlt.le]
      rw [← pair.2]
      exact pair_contact_iff (drawingWitness h v) (drawingWitness h w)
        (drawing_path h v) (drawing_path h w) pair.1
    · have hgt : w.val < v.val := by
        have ne : v.val ≠ w.val := fun he => hne (Fin.ext he)
        omega
      have pair := drawing_pair h w v hgt
      simp only [drawingAdj,if_neg hne,min_eq_right hgt.le,max_eq_left hgt.le]
      rw [← pair.2,pair_contact_iff (drawingWitness h w) (drawingWitness h v)
        (drawing_path h w) (drawing_path h v) pair.1]
      exact exists_congr (fun _ => and_comm)
  edge_disjoint := by
    intro v w hne x
    by_cases hlt : v.val < w.val
    · exact pair_directions_disjoint (drawingWitness h v) (drawingWitness h w)
        (drawing_path h v) (drawing_path h w) (drawing_pair h v w hlt).1 x
    · have hgt : w.val < v.val := by
        have ne : v.val ≠ w.val := fun he => hne (Fin.ext he)
        omega
      exact (pair_directions_disjoint (drawingWitness h w) (drawingWitness h v)
        (drawing_path h w) (drawing_path h v) (drawing_pair h w v hgt).1 x).symm
  touch_only := by
    intro v w hne x hx hy
    by_cases hlt : v.val < w.val
    · exact pair_touch_only (drawingWitness h v) (drawingWitness h w)
        (drawing_path h v) (drawing_path h w) (drawing_pair h v w hlt).1 x hx hy
    · have hgt : w.val < v.val := by
        have ne : v.val ≠ w.val := fun he => hne (Fin.ext he)
        omega
      exact (pair_touch_only (drawingWitness h w) (drawingWitness h v)
        (drawing_path h w) (drawing_path h v) (drawing_pair h w v hgt).1 x hy hx).symm

theorem checkedRepresentation_bend_bound {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) :
    ((checkedRepresentation h).path v).segments ≤ 3 :=
  (drawingWitness h v).at_most_two_bends (drawing_path h v)

theorem gadget_graph_shape : drawingAdj 52 gadgetEdges = CPGGadget.adj := by
  funext v w
  have h : ∀ v w : Fin 52, drawingAdj 52 gadgetEdges v w = CPGGadget.adj v w := by decide
  exact h v w

/-- Geometric B2 existence, not just successful evaluation of a Boolean predicate. -/
theorem gadget_has_B2_representation : ∃ R : Representation 52,
    R.adj = CPGGadget.adj ∧ ∀ v, (R.path v).segments ≤ 3 := by
  refine ⟨checkedRepresentation gadget_coordinate_check,gadget_graph_shape,?_⟩
  exact checkedRepresentation_bend_bound gadget_coordinate_check

#print axioms checkedRepresentation
#print axioms checkedRepresentation_bend_bound
#print axioms gadget_has_B2_representation

end CPGCoordinateCertificate
