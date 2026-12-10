import SegmentIntersection
import PolylineGeometry

/-! Construct actual simple segment chains from the finite B2 path predicate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate

open CPGSegmentDirections CPGPolyline

structure PathWitness (p : Path) where
  grid : GridPath
  start_eq : grid.piece.start = p.headD (0,0)
  finish_eq : grid.piece.finish = p.getLastD (0,0)
  count_eq : grid.segments+1 = p.length
  trace_iff : ∀ x, x ∈ grid.piece.trace ↔ ∃ s ∈ segments p, onBox s.1 s.2 x
  direction_source : ∀ x d, d ∈ grid.piece.dirs x →
    ∃ s ∈ segments p, d ∈ directions s.1 s.2 x

def segmentWitness (a b : Point) (h : axial (a,b) = true) : PathWitness [a,b] where
  grid := {
    piece := segmentPiece a b (axial_properties a b h).1 (axial_properties a b h).2
    segments := 1
    realized := Realized.segment a b _ _ }
  start_eq := rfl
  finish_eq := rfl
  count_eq := rfl
  trace_iff := by intro x; simp [segments,segmentPiece]
  direction_source := by intro x d hd; exact ⟨(a,b),by simp [segments],hd⟩

theorem segments_append (p : Path) (b : Point) (hne : p ≠ []) :
    segments (p++[b]) = segments p ++ [(p.getLastD (0,0),b)] := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | cons a p ih =>
      cases p with
      | nil => rfl
      | cons c p =>
          simp only [segments,List.tail_cons,List.cons_append,List.zip_cons_cons]
          have h := ih (by simp)
          simp only [segments,List.tail_cons] at h
          simpa using congrArg (List.cons (a,c)) h

def PathWitness.extend {p : Path} (W : PathWitness p) (a b : Point)
    (hnon : p ≠ []) (last : p.getLastD (0,0) = a)
    (hab : axial (a,b) = true)
    (single : ∀ x, x ∈ W.grid.piece.trace → onBox a b x → x = a) :
    PathWitness (p++[b]) := by
  let B := segmentPiece a b (axial_properties a b hab).1 (axial_properties a b hab).2
  have join : W.grid.piece.finish = B.start := W.finish_eq.trans last
  have meets : ∀ x, x ∈ W.grid.piece.trace → x ∈ B.trace → x = W.grid.piece.finish := by
    intro x hx hy
    exact (single x hx hy).trans join.symm
  refine {
    grid := {
      piece := W.grid.piece.append B join meets
      segments := W.grid.segments+1
      realized := Realized.append W.grid.realized (Realized.segment a b _ _) join meets }
    start_eq := ?_
    finish_eq := ?_
    count_eq := ?_
    trace_iff := ?_
    direction_source := ?_ }
  · change W.grid.piece.start = (p++[b]).headD (0,0)
    cases p with
    | nil => exact False.elim (hnon rfl)
    | cons c p => exact W.start_eq
  · simp [Piece.append,B,segmentPiece]
  · change W.grid.segments+1+1 = (p++[b]).length
    simp [W.count_eq]
  · intro x
    change (x ∈ W.grid.piece.trace ∨ onBox a b x) ↔ _
    rw [W.trace_iff,segments_append p b hnon,last]
    simp
  · intro x d hd
    change d ∈ W.grid.piece.dirs x ∪ directions a b x at hd
    rw [segments_append p b hnon,last]
    rcases Finset.mem_union.mp hd with h|h
    · obtain ⟨s,hs,hd⟩ := W.direction_source x d h
      exact ⟨s,List.mem_append_left _ hs,hd⟩
    · exact ⟨(a,b),by simp,h⟩

#print axioms PathWitness.extend

theorem pathCheck_two (a b : Point) :
    pathCheck [a,b] = true ↔ axial (a,b) = true := by
  simp [pathCheck,segments,List.range_succ]

theorem pathCheck_three (a b c : Point) :
    pathCheck [a,b,c] = true ↔
      axial (a,b) = true ∧ axial (b,c) = true ∧ intersection (a,b) (b,c) = .point b := by
  simp [pathCheck,segments,List.range_succ,and_assoc]

theorem pathCheck_four (a b c d : Point) :
    pathCheck [a,b,c,d] = true ↔
      axial (a,b) = true ∧ axial (b,c) = true ∧ axial (c,d) = true ∧
      intersection (a,b) (b,c) = .point b ∧ intersection (a,b) (c,d) = .none ∧
      intersection (b,c) (c,d) = .point c := by
  simp [pathCheck,segments,List.range_succ,and_assoc]

def threeWitness (a b c : Point) (hab : axial (a,b) = true) (hbc : axial (b,c) = true)
    (hit : intersection (a,b) (b,c) = .point b) : PathWitness [a,b,c] :=
  (segmentWitness a b hab).extend b c (by simp) rfl hbc (by
    intro x hx hy
    exact (intersection_point_iff (a,b) (b,c) hab hbc b hit x).mp ⟨hx,hy⟩)

def fourWitness (a b c d : Point) (hab : axial (a,b) = true) (hbc : axial (b,c) = true)
    (hcd : axial (c,d) = true) (hit : intersection (a,b) (b,c) = .point b)
    (none : intersection (a,b) (c,d) = .none)
    (hit' : intersection (b,c) (c,d) = .point c) : PathWitness [a,b,c,d] :=
  (threeWitness a b c hab hbc hit).extend c d (by simp) rfl hcd (by
    intro x hx hy
    obtain ⟨s,hs,hon⟩ := ((threeWitness a b c hab hbc hit).trace_iff x).mp hx
    simp [segments] at hs
    rcases hs with he|he
    · subst s
      exact False.elim (intersection_none (a,b) (c,d) hab hcd none x ⟨hon,hy⟩)
    · subst s
      exact (intersection_point_iff (b,c) (c,d) hbc hcd c hit' x).mp ⟨hon,hy⟩)

theorem pathCheck_sound (p : Path) (h : pathCheck p = true) : Nonempty (PathWitness p) := by
  have hlen : p.length ≤ 4 := by
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.2
  cases p with
  | nil => simp [pathCheck] at h
  | cons a p =>
      cases p with
      | nil => simp [pathCheck] at h
      | cons b p =>
          cases p with
          | nil => exact ⟨segmentWitness a b ((pathCheck_two a b).mp h)⟩
          | cons c p =>
              cases p with
              | nil =>
                  obtain ⟨hab,hbc,hit⟩ := (pathCheck_three a b c).mp h
                  exact ⟨threeWitness a b c hab hbc hit⟩
              | cons d p =>
                  cases p with
                  | nil =>
                      obtain ⟨hab,hbc,hcd,hit,none,hit'⟩ := (pathCheck_four a b c d).mp h
                      exact ⟨fourWitness a b c d hab hbc hcd hit none hit'⟩
                  | cons e p => simp at hlen

theorem PathWitness.at_most_two_bends {p : Path} (W : PathWitness p)
    (h : pathCheck p = true) : W.grid.segments ≤ 3 := by
  simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hlen := h.1.1.2
  have count := W.count_eq
  omega

#print axioms pathCheck_sound
#print axioms PathWitness.at_most_two_bends

end CPGCoordinateCertificate
