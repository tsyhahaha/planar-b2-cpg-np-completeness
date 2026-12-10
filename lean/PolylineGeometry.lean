import SegmentDirections
import AssignedContactBudget

/-!
Simple rectilinear grid paths are built from actual integer-coordinate segments.
The edge-disjoint and endpoint-contact conditions below are the usual discrete
grid-path definition of a CPG representation. They are stated using directions
and traces computed by segment concatenation, not arbitrary charge variables.
The construction is not yet connected to the executable coordinate checker.
-/

set_option autoImplicit false

namespace CPGPolyline

open CPGSegmentDirections

/-- A piece is realized by a simple chain of `k` nontrivial axial segments. -/
inductive Realized : Piece → Nat → Prop where
  | segment (a b : Point) (hne : a ≠ b) (axis : a.1 = b.1 ∨ a.2 = b.2) :
      Realized (segmentPiece a b hne axis) 1
  | append {A B : Piece} {k l : Nat} (hA : Realized A k) (hB : Realized B l)
      (join : A.finish = B.start)
      (single : ∀ p, p ∈ A.trace → p ∈ B.trace → p = A.finish) :
      Realized (A.append B join single) (k+l)

structure GridPath where
  piece : Piece
  segments : Nat
  realized : Realized piece segments

def GridPath.endpoint (P : GridPath) (b : Bool) : Point :=
  if b then P.piece.finish else P.piece.start

theorem GridPath.endpoint_mem (P : GridPath) (b : Bool) :
    P.endpoint b ∈ P.piece.trace := by
  cases b
  · exact P.piece.start_mem
  · exact P.piece.finish_mem

theorem GridPath.endpoint_iff (P : GridPath) (p : Point) :
    (∃ b, p = P.endpoint b) ↔ p = P.piece.start ∨ p = P.piece.finish := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

/-- Two paths cannot use the same grid edge; all meetings use a global endpoint. -/
structure Representation (n : Nat) where
  path : Fin n → GridPath
  adj : Fin n → Fin n → Bool
  no_loop : ∀ v, adj v v = false
  adjacency : ∀ v w, v ≠ w →
    (adj v w = true ↔ ∃ p, p ∈ (path v).piece.trace ∧ p ∈ (path w).piece.trace)
  edge_disjoint : ∀ v w, v ≠ w → ∀ p,
    Disjoint ((path v).piece.dirs p) ((path w).piece.dirs p)
  touch_only : ∀ v w, v ≠ w → ∀ p,
    p ∈ (path v).piece.trace → p ∈ (path w).piece.trace →
    (∃ b, p = (path v).endpoint b) ∨ (∃ b, p = (path w).endpoint b)

namespace Representation

variable {n : Nat} (R : Representation n)

theorem edge_ne {v w : Fin n} (h : R.adj v w = true) : v ≠ w := by
  intro e
  subst w
  simp [R.no_loop v] at h

theorem symmetric (v w : Fin n) : R.adj v w = R.adj w v := by
  apply Bool.eq_iff_iff.mpr
  by_cases e : v = w
  · subst w
    rfl
  · rw [R.adjacency v w e,R.adjacency w v (Ne.symm e)]
    exact exists_congr (fun _ => and_comm)

noncomputable def selectPoint (s : Set Point) : Point := by
  classical
  exact if h : ∃ p, p ∈ s then Classical.choose h else (0,0)

theorem selectPoint_mem (s : Set Point) (h : ∃ p, p ∈ s) : selectPoint s ∈ s := by
  simp only [selectPoint,dif_pos h]
  exact Classical.choose_spec h

noncomputable def contact (v w : Fin n) : Point :=
  selectPoint ((R.path v).piece.trace ∩ (R.path w).piece.trace)

theorem contact_symmetric (v w : Fin n) : R.contact v w = R.contact w v := by
  simp only [contact,Set.inter_comm]

theorem contact_mem {v w : Fin n} (h : R.adj v w = true) :
    R.contact v w ∈ (R.path v).piece.trace ∧
    R.contact v w ∈ (R.path w).piece.trace := by
  exact selectPoint_mem _ ((R.adjacency v w (R.edge_ne h)).mp h)

/-- Extract all hypotheses of the proved endpoint-charge theorem from geometry. -/
noncomputable def toModel : CPGAssignedContact.Model n where
  adj := R.adj
  no_loop := R.no_loop
  symmetric := R.symmetric
  endpoint := fun v => (R.path v).endpoint
  distinct := fun v => (R.path v).piece.distinct
  contact := R.contact
  contact_symmetric := fun v w _ => R.contact_symmetric v w
  covered := by
    intro v w h
    exact R.touch_only v w (R.edge_ne h) _ (R.contact_mem h).1 (R.contact_mem h).2
  dirs := fun v => (R.path v).piece.dirs
  disjoint := by
    intro p v _ w _ hne
    exact R.edge_disjoint v w hne p
  endpoint_card := by
    intro v b
    rw [(R.path v).piece.card _ ((R.path v).endpoint_mem b)]
    cases b <;> simp [GridPath.endpoint]
  neighbor_card := by
    intro v w h
    rw [(R.path w).piece.card _ (R.contact_mem h).2]
    simp only [(R.path w).endpoint_iff]

/-- Restrict a drawing to any injectively selected induced subgraph. -/
def restrict {m : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) :
    Representation m where
  path := fun v => R.path (f v)
  adj := fun v w => R.adj (f v) (f w)
  no_loop := fun v => R.no_loop (f v)
  adjacency := fun v w h => R.adjacency (f v) (f w) (fun e => h (hf e))
  edge_disjoint := fun v w h => R.edge_disjoint (f v) (f w) (fun e => h (hf e))
  touch_only := fun v w h => R.touch_only (f v) (f w) (fun e => h (hf e))

theorem base_root_occupied (R : Representation 13)
    (shape : R.adj = CPGAssignedContact.Model.baseAdj) :
    ∃ w b, R.adj 0 w = true ∧ (R.path 0).endpoint b ∈ (R.path w).piece.trace := by
  obtain ⟨w,b,he,hb⟩ :=
    CPGAssignedContact.Model.base_root_has_assigned_endpoint R.toModel shape
  have hc := (R.contact_mem he).2
  change R.contact 0 w = (R.path 0).endpoint b at hb
  rw [hb] at hc
  exact ⟨w,b,he,hc⟩

#print axioms toModel
#print axioms base_root_occupied

end Representation
end CPGPolyline
