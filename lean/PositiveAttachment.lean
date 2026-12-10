import IndexedDrawing

/-! Geometric positive attachment with explicit clearance hypotheses. The
attachment path is a single axial segment. Its addition to a one-bend core
path yields at most two bends. The hypotheses must still be supplied by the
scaled-coordinate construction; this is not the full positive reduction. -/

set_option autoImplicit false

namespace CPGPositiveAttachment

open CPGSegmentDirections CPGPolyline

variable {V W : Type} [DecidableEq V] [DecidableEq W]

structure Placement (R : IndexedDrawing V) (Q : IndexedDrawing W) (v : V) (r : W) where
  tip : Point
  distinct : (R.path v).piece.finish ≠ tip
  axial : (R.path v).piece.finish.1 = tip.1 ∨ (R.path v).piece.finish.2 = tip.2
  core_clear : ∀ w p, onBox (R.path v).piece.finish tip p →
    p ∈ (R.path w).piece.trace → w = v ∧ p = (R.path v).piece.finish
  separate : ∀ u w p, p ∈ (R.path u).piece.trace → p ∉ (Q.path w).piece.trace
  gadget_clear : ∀ w p, onBox (R.path v).piece.finish tip p →
    p ∈ (Q.path w).piece.trace → w = r ∧ p = tip
  root_touch : tip ∈ (Q.path r).piece.trace

namespace Placement

variable {R : IndexedDrawing V} {Q : IndexedDrawing W} {v : V} {r : W}
variable (P : Placement R Q v r)

def stub : Piece := segmentPiece (R.path v).piece.finish P.tip P.distinct P.axial

theorem stub_single (p : Point) (hp : p ∈ (R.path v).piece.trace)
    (hb : p ∈ P.stub.trace) : p = (R.path v).piece.finish :=
  (P.core_clear v p hb hp).2

def extended : GridPath where
  piece := (R.path v).piece.append P.stub rfl P.stub_single
  segments := (R.path v).segments+1
  realized := Realized.append (R.path v).realized
    (Realized.segment (R.path v).piece.finish P.tip P.distinct P.axial) rfl P.stub_single

def corePath (u : V) : GridPath := if u = v then P.extended else R.path u

theorem corePath_trace (u : V) (p : Point) :
    p ∈ (P.corePath u).piece.trace ↔
      p ∈ (R.path u).piece.trace ∨ (u = v ∧ p ∈ P.stub.trace) := by
  by_cases h : u = v
  · subst u; simp [corePath,extended,Piece.append]
  · simp [corePath,h]

theorem corePath_dirs (u : V) (p : Point) :
    (P.corePath u).piece.dirs p = (R.path u).piece.dirs p ∪
      (if u = v then P.stub.dirs p else ∅) := by
  by_cases h : u = v
  · subst u; simp [corePath,extended,Piece.append]
  · simp [corePath,h]

theorem old_endpoint_preserved (u : V) (p : Point)
    (avoid : u = v → p ≠ (R.path v).piece.finish)
    (h : ∃ b, p = (R.path u).endpoint b) : ∃ b, p = (P.corePath u).endpoint b := by
  by_cases hu : u = v
  · subst u
    obtain ⟨b,hb⟩ := h
    cases b
    · refine ⟨false,?_⟩
      simpa [corePath,extended,GridPath.endpoint,Piece.append] using hb
    · exact False.elim (avoid rfl hb)
  · simpa [corePath,hu] using h

theorem core_meeting (u w : V) (hne : u ≠ w) (p : Point) :
    (p ∈ (P.corePath u).piece.trace ∧ p ∈ (P.corePath w).piece.trace) ↔
      (p ∈ (R.path u).piece.trace ∧ p ∈ (R.path w).piece.trace) := by
  rw [P.corePath_trace,P.corePath_trace]
  constructor
  · rintro ⟨hu|⟨hu,hb⟩,hw|⟨hw,hc⟩⟩
    · exact ⟨hu,hw⟩
    · exact False.elim (hne ((P.core_clear u p hc hu).1.trans hw.symm))
    · exact False.elim (hne (hu.trans (P.core_clear w p hb hw).1.symm))
    · exact False.elim (hne (hu.trans hw.symm))
  · rintro ⟨hu,hw⟩; exact ⟨Or.inl hu,Or.inl hw⟩

theorem cross_meeting (u : V) (w : W) (p : Point) :
    (p ∈ (P.corePath u).piece.trace ∧ p ∈ (Q.path w).piece.trace) ↔
      (u = v ∧ w = r ∧ p = P.tip) := by
  rw [P.corePath_trace]
  constructor
  · rintro ⟨hu|⟨hu,hb⟩,hw⟩
    · exact False.elim (P.separate u w p hu hw)
    · exact ⟨hu,P.gadget_clear w p hb hw⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Or.inr ⟨rfl,P.stub.finish_mem⟩,P.root_touch⟩

theorem core_touch (u w : V) (hne : u ≠ w) (p : Point)
    (hu : p ∈ (P.corePath u).piece.trace) (hw : p ∈ (P.corePath w).piece.trace) :
    (∃ b, p = (P.corePath u).endpoint b) ∨ (∃ b, p = (P.corePath w).endpoint b) := by
  have old := (P.core_meeting u w hne p).mp ⟨hu,hw⟩
  have au : u = v → p ≠ (R.path v).piece.finish := by
    intro huv hp
    have h := (P.core_clear w p (by rw [hp]; exact P.stub.start_mem) old.2).1
    exact hne (huv.trans h.symm)
  have aw : w = v → p ≠ (R.path v).piece.finish := by
    intro hwv hp
    have h := (P.core_clear u p (by rw [hp]; exact P.stub.start_mem) old.1).1
    exact hne (h.trans hwv.symm)
  exact (R.touch_only u w hne p old.1 old.2).imp
    (P.old_endpoint_preserved u p au) (P.old_endpoint_preserved w p aw)

theorem core_disjoint (u w : V) (hne : u ≠ w) (p : Point) :
    Disjoint ((P.corePath u).piece.dirs p) ((P.corePath w).piece.dirs p) := by
  rw [P.corePath_dirs,P.corePath_dirs]
  apply Finset.disjoint_left.mpr
  intro d hu hw
  rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hw with hw|hw
  · exact Finset.disjoint_left.mp (R.edge_disjoint u w hne p) hu hw
  · split_ifs at hw with hv
    · have a := (R.path u).piece.support p d hu
      have b := P.stub.support p d hw
      exact hne ((P.core_clear u p b.1 a.1).1.trans hv.symm)
    · exact Finset.notMem_empty d hw
  · split_ifs at hu with hv
    · have a := (R.path w).piece.support p d hw
      have b := P.stub.support p d hu
      exact hne (hv.trans (P.core_clear w p b.1 a.1).1.symm)
    · exact Finset.notMem_empty d hu
  · split_ifs at hu hw with hv hwv
    · exact hne (hv.trans hwv.symm)
    all_goals simp_all

theorem cross_disjoint (u : V) (w : W) (p : Point) :
    Disjoint ((P.corePath u).piece.dirs p) ((Q.path w).piece.dirs p) := by
  rw [P.corePath_dirs]
  apply Finset.disjoint_left.mpr
  intro d hu hw
  rcases Finset.mem_union.mp hu with hu|hu
  · exact P.separate u w p ((R.path u).piece.support p d hu).1
      ((Q.path w).piece.support p d hw).1
  · split_ifs at hu with hv
    · have single : ∀ p, p ∈ P.stub.trace → p ∈ (Q.path w).piece.trace → p = P.stub.finish :=
        fun p hp hq => (P.gadget_clear w p hp hq).2
      exact Finset.disjoint_left.mp (Piece.disjoint_at_join P.stub (Q.path w).piece single p) hu hw
    · exact Finset.notMem_empty d hu

def graph : V ⊕ W → V ⊕ W → Bool
  | .inl u, .inl w => R.adj u w
  | .inr u, .inr w => Q.adj u w
  | .inl u, .inr w => decide (u = v ∧ w = r)
  | .inr w, .inl u => decide (u = v ∧ w = r)

def drawing : IndexedDrawing (V ⊕ W) where
  path := Sum.elim P.corePath Q.path
  adj := graph (R := R) (Q := Q) (v := v) (r := r)
  no_loop := by
    intro u
    cases u with
    | inl u => exact R.no_loop u
    | inr u => exact Q.no_loop u
  adjacency := by
    intro u w hne
    cases u with
    | inl u =>
        cases w with
        | inl w =>
            have ne : u ≠ w := fun h => hne (congrArg Sum.inl h)
            exact (R.adjacency u w ne).trans
              (exists_congr (fun p => (P.core_meeting u w ne p).symm))
        | inr w =>
            change decide (u = v ∧ w = r) = true ↔ _
            simp only [decide_eq_true_eq,Sum.elim_inl,Sum.elim_inr]
            rw [show (∃ p, p ∈ (P.corePath u).piece.trace ∧ p ∈ (Q.path w).piece.trace) ↔
              ∃ p, u = v ∧ w = r ∧ p = P.tip from exists_congr (P.cross_meeting u w)]
            simp
    | inr u =>
        cases w with
        | inl w =>
            change decide (w = v ∧ u = r) = true ↔ _
            simp only [decide_eq_true_eq,Sum.elim_inl,Sum.elim_inr]
            rw [show (∃ p, p ∈ (Q.path u).piece.trace ∧ p ∈ (P.corePath w).piece.trace) ↔
              ∃ p, w = v ∧ u = r ∧ p = P.tip from
                exists_congr (fun p => and_comm.trans (P.cross_meeting w u p))]
            simp
        | inr w => exact Q.adjacency u w (fun h => hne (congrArg Sum.inr h))
  edge_disjoint := by
    intro u w hne p
    cases u with
    | inl u =>
        cases w with
        | inl w => exact P.core_disjoint u w (fun h => hne (congrArg Sum.inl h)) p
        | inr w => exact P.cross_disjoint u w p
    | inr u =>
        cases w with
        | inl w => exact (P.cross_disjoint w u p).symm
        | inr w => exact Q.edge_disjoint u w (fun h => hne (congrArg Sum.inr h)) p
  touch_only := by
    intro u w hne p hu hw
    cases u with
    | inl u =>
        cases w with
        | inl w => exact P.core_touch u w (fun h => hne (congrArg Sum.inl h)) p hu hw
        | inr w =>
            obtain ⟨rfl,rfl,rfl⟩ := (P.cross_meeting u w p).mp ⟨hu,hw⟩
            exact Or.inl ⟨true,by simp [corePath,extended,Piece.append,GridPath.endpoint,stub,segmentPiece]⟩
    | inr u =>
        cases w with
        | inl w =>
            obtain ⟨rfl,rfl,rfl⟩ := (P.cross_meeting w u p).mp ⟨hw,hu⟩
            exact Or.inr ⟨true,by simp [corePath,extended,Piece.append,GridPath.endpoint,stub,segmentPiece]⟩
        | inr w => exact Q.touch_only u w (fun h => hne (congrArg Sum.inr h)) p hu hw

theorem bend_bound (core : ∀ u, (R.path u).segments ≤ 3)
    (target : (R.path v).segments ≤ 2) (gadget : ∀ u, (Q.path u).segments ≤ 3)
    (u : V ⊕ W) : (P.drawing.path u).segments ≤ 3 := by
  cases u with
  | inl u =>
      change (P.corePath u).segments ≤ 3
      by_cases h : u = v
      · subst u
        simpa [corePath,extended] using Nat.add_le_add_right target 1
      · simpa [corePath,h] using core u
  | inr u => exact gadget u

#print axioms core_meeting
#print axioms cross_meeting
#print axioms core_touch
#print axioms core_disjoint
#print axioms cross_disjoint
#print axioms drawing
#print axioms bend_bound

end Placement
end CPGPositiveAttachment
