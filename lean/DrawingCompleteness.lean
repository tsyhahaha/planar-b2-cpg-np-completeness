import PathExtraction
import CoordinateRankCompression
import Mathlib.Data.List.OfFn

/-! Every geometric B2 representation has a bounded coordinate certificate.
This establishes witness completeness and the coordinate bound, not a running
time theorem for a serialized verifier on the source foundation's machine. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate
open CPGSegmentDirections CPGPolyline

namespace PathDescription

theorem ends_iff {A : Piece} {p : Path} (D : PathDescription A p) (x : Point) :
    x ∈ ends p ↔ x = A.start ∨ x = A.finish := by
  rw [D.start_eq,D.finish_eq]
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false]

theorem contact_iff {A B : Piece} {p q : Path}
    (DA : PathDescription A p) (DB : PathDescription B q) :
    contact p q = true ↔ ∃ x, x ∈ A.trace ∧ x ∈ B.trace := by
  simp only [contact,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨s,hs,t,ht,hne⟩
    have sax := pathCheck_axial DA.checked s hs
    have tax := pathCheck_axial DB.checked t ht
    cases hit : intersection s t with
    | none => exact False.elim (hne hit)
    | point x =>
      have hx := (intersection_point_iff s t sax tax x hit x).mpr rfl
      exact ⟨x,(DA.trace_iff x).mpr ⟨s,hs,hx.1⟩,(DB.trace_iff x).mpr ⟨t,ht,hx.2⟩⟩
    | overlap =>
      obtain ⟨x,d,hd,he⟩ := overlap_common_direction s t sax tax hit
      exact ⟨x,(DA.trace_iff x).mpr ⟨s,hs,(Finset.mem_filter.mp hd).2.1⟩,
        (DB.trace_iff x).mpr ⟨t,ht,(Finset.mem_filter.mp he).2.1⟩⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨s,hs,hx⟩ := (DA.trace_iff x).mp hx
    obtain ⟨t,ht,hy⟩ := (DB.trace_iff x).mp hy
    refine ⟨s,hs,t,ht,?_⟩
    intro hit
    exact intersection_none s t (pathCheck_axial DA.checked s hs)
      (pathCheck_axial DB.checked t ht) hit x ⟨hx,hy⟩

end PathDescription

theorem representation_pairSafe {n : Nat} (R : Representation n)
    (v w : Fin n) (hne : v ≠ w) (p q : Path)
    (DA : PathDescription (R.path v).piece p) (DB : PathDescription (R.path w).piece q) :
    pairSafe p q = true := by
  simp only [pairSafe,List.all_eq_true]
  intro s hs t ht
  have sax := pathCheck_axial DA.checked s hs
  have tax := pathCheck_axial DB.checked t ht
  cases hit : intersection s t with
  | none => rfl
  | point x =>
    have hx := (intersection_point_iff s t sax tax x hit x).mpr rfl
    have memA := (DA.trace_iff x).mpr ⟨s,hs,hx.1⟩
    have memB := (DB.trace_iff x).mpr ⟨t,ht,hx.2⟩
    have he := R.touch_only v w hne x memA memB
    change (ends p ++ ends q).contains x = true
    simp only [List.contains_iff_mem,List.mem_append]
    rcases he with he|he
    · exact Or.inl ((DA.ends_iff x).mpr (((R.path v).endpoint_iff x).mp he))
    · exact Or.inr ((DB.ends_iff x).mpr (((R.path w).endpoint_iff x).mp he))
  | overlap =>
    obtain ⟨x,d,hd,he⟩ := overlap_common_direction s t sax tax hit
    have hd' := (DA.direction_iff x d).mpr ⟨s,hs,hd⟩
    have he' := (DB.direction_iff x d).mpr ⟨t,ht,he⟩
    exact False.elim (Finset.disjoint_left.mp (R.edge_disjoint v w hne x) hd' he')

theorem descriptions_checked {n : Nat} (R : Representation n)
    (ps : Fin n → Path) (D : ∀ v, PathDescription (R.path v).piece (ps v))
    (es : List (Nat × Nat)) (shape : R.adj = drawingAdj n es) :
    drawingCheck (List.ofFn ps) es = true := by
  simp only [drawingCheck,Bool.and_eq_true,List.all_eq_true,List.length_ofFn]
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hp
    exact (D v).checked
  · intro i hi j hj
    by_cases hij : i < j
    · have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      let v : Fin n := ⟨i,hi'⟩
      let w : Fin n := ⟨j,hj'⟩
      have hne : v ≠ w := by intro he; have := congrArg Fin.val he; dsimp [v,w] at this; omega
      have safe := representation_pairSafe R v w hne (ps v) (ps w) (D v) (D w)
      have contact_eq : contact (ps v) (ps w) = es.contains (i,j) := by
        apply Bool.eq_iff_iff.mpr
        rw [(D v).contact_iff (D w),←R.adjacency v w hne,shape]
        simp [drawingAdj,hne,v,w,min_eq_left hij.le,max_eq_right hij.le]
      have gi : (List.ofFn ps).getD i [] = ps v := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi'),List.getElem_ofFn]
      have gj : (List.ofFn ps).getD j [] = ps w := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj'),List.getElem_ofFn]
      simpa only [if_pos hij,gi,gj,Bool.and_eq_true,beq_iff_eq] using And.intro safe contact_eq
    · simp [hij]

theorem geometric_certificate {n : Nat} (R : Representation n)
    (hb : ∀ v, (R.path v).segments ≤ 3)
    (es : List (Nat × Nat)) (shape : R.adj = drawingAdj n es) :
    ∃ ps : List Path, ps.length = n ∧ drawingCheck ps es = true := by
  classical
  have exists_path : ∀ v, ∃ p : Path, PathDescription (R.path v).piece p := by
    intro v
    obtain ⟨p,hp,_⟩ := realized_description (R.path v).realized (hb v)
    exact ⟨p,hp⟩
  choose ps D using exists_path
  exact ⟨List.ofFn ps,List.length_ofFn,descriptions_checked R ps D es shape⟩

theorem geometric_bounded_certificate {n : Nat} (R : Representation n)
    (hb : ∀ v, (R.path v).segments ≤ 3)
    (es : List (Nat × Nat)) (shape : R.adj = drawingAdj n es) :
    ∃ ps : List Path, ps.length = n ∧ drawingCheck ps es = true ∧
      ∀ p ∈ ps, ∀ q ∈ p, 0 ≤ q.1 ∧ q.1 ≤ 4*n ∧ 0 ≤ q.2 ∧ q.2 ≤ 4*n := by
  obtain ⟨ps,hlen,hcheck⟩ := geometric_certificate R hb es shape
  obtain ⟨qs,qlen,qcheck,qbound⟩ := CoordinateRank.bounded_certificate hcheck
  exact ⟨qs,qlen.trans hlen,qcheck,by simpa only [hlen] using qbound⟩

theorem b2_iff_bounded_certificate (n : Nat) (es : List (Nat × Nat)) :
    (∃ R : Representation n, R.adj = drawingAdj n es ∧
      ∀ v, (R.path v).segments ≤ 3) ↔
    ∃ ps : List Path, ps.length = n ∧ drawingCheck ps es = true ∧
      ∀ p ∈ ps, ∀ q ∈ p, 0 ≤ q.1 ∧ q.1 ≤ 4*n ∧ 0 ≤ q.2 ∧ q.2 ≤ 4*n := by
  constructor
  · rintro ⟨R,shape,hb⟩
    exact geometric_bounded_certificate R hb es shape
  · rintro ⟨ps,rfl,hcheck,_⟩
    exact ⟨checkedRepresentation hcheck,rfl,checkedRepresentation_bend_bound hcheck⟩

#print axioms representation_pairSafe
#print axioms descriptions_checked
#print axioms geometric_certificate
#print axioms geometric_bounded_certificate
#print axioms b2_iff_bounded_certificate

end CPGCoordinateCertificate
