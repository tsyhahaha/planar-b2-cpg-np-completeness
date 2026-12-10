import DrawingSoundness
import Mathlib.Order.Hom.Basic

/-! Exact preservation of the finite segment predicates under separate strictly
increasing coordinate changes. This covers translation and positive integral
scaling. It does not yet prove attachment or finite-rank compression. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate

structure IncreasingCoordinates where
  x : Int → Int
  y : Int → Int
  x_strict : StrictMono x
  y_strict : StrictMono y

namespace IncreasingCoordinates

variable (F : IncreasingCoordinates)

def point (p : Point) : Point := (F.x p.1,F.y p.2)
def segment (s : Segment) : Segment := (F.point s.1,F.point s.2)
def hit : Hit → Hit
  | .none => .none
  | .overlap => .overlap
  | .point p => .point (F.point p)

theorem point_injective : Function.Injective F.point := by
  intro p q h
  exact Prod.ext (F.x_strict.injective (congrArg Prod.fst h))
    (F.y_strict.injective (congrArg Prod.snd h))

theorem hit_injective : Function.Injective F.hit := by
  intro a b h
  cases a <;> cases b <;> simp_all [hit,F.point_injective.eq_iff]

theorem between_x (a b c : Int) :
    between (F.x a) (F.x b) (F.x c) = between a b c := by
  simp only [between,←F.x_strict.monotone.map_min,←F.x_strict.monotone.map_max,
    F.x_strict.le_iff_le]

theorem between_y (a b c : Int) :
    between (F.y a) (F.y b) (F.y c) = between a b c := by
  simp only [between,←F.y_strict.monotone.map_min,←F.y_strict.monotone.map_max,
    F.y_strict.le_iff_le]

theorem onSegment_map (p : Point) (s : Segment) :
    onSegment (F.point p) (F.segment s) = onSegment p s := by
  simp only [onSegment,point,segment,F.between_x,F.between_y]

theorem onBox_map (a b p : Point) :
    CPGSegmentDirections.onBox (F.point a) (F.point b) (F.point p) ↔
      CPGSegmentDirections.onBox a b p := by
  simp only [CPGSegmentDirections.onBox,point,
    ←F.x_strict.monotone.map_min,←F.x_strict.monotone.map_max,
    ←F.y_strict.monotone.map_min,←F.y_strict.monotone.map_max,
    F.x_strict.le_iff_le,F.y_strict.le_iff_le]

theorem axial_map (s : Segment) : axial (F.segment s) = axial s := by
  have hx : (F.x s.1.1 == F.x s.2.1) = (s.1.1 == s.2.1) :=
    Bool.eq_iff_iff.mpr (by simp [F.x_strict.injective.eq_iff])
  have hy : (F.y s.1.2 == F.y s.2.2) = (s.1.2 == s.2.2) :=
    Bool.eq_iff_iff.mpr (by simp [F.y_strict.injective.eq_iff])
  simpa only [axial,segment,point] using congrArg₂ (· != ·) hx hy

theorem intersection_map (s t : Segment) :
    intersection (F.segment s) (F.segment t) = F.hit (intersection s t) := by
  rcases s with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases t with ⟨⟨e,f⟩,⟨g,h⟩⟩
  by_cases hb : b = d <;> by_cases hf : f = h
  all_goals
    simp only [intersection,segment,point,Id.run,pure]
    simp only [←F.x_strict.monotone.map_min,←F.x_strict.monotone.map_max,
      ←F.y_strict.monotone.map_min,←F.y_strict.monotone.map_max,
      F.x_strict.lt_iff_lt,F.y_strict.lt_iff_lt]
    simp [hb,hf,F.y_strict.injective.eq_iff,F.x_strict.injective.eq_iff]
    split_ifs <;> simp_all [hit,point,onSegment,F.between_x,F.between_y]

#print axioms intersection_map

def path (p : Path) : Path := p.map F.point

theorem segments_map (p : Path) : segments (F.path p) = (segments p).map F.segment := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      cases p with
      | nil => rfl
      | cons b p =>
          simpa [path,segments,segment] using congrArg (List.cons (F.point a,F.point b)) ih

theorem axial_points (a b : Point) : axial (F.point a,F.point b) = axial (a,b) :=
  F.axial_map (a,b)

theorem intersection_points (a b c d : Point) :
    intersection (F.point a,F.point b) (F.point c,F.point d) =
      F.hit (intersection (a,b) (c,d)) := F.intersection_map (a,b) (c,d)

theorem hit_point_iff (h : Hit) (p : Point) :
    F.hit h = .point (F.point p) ↔ h = .point p := by
  change F.hit h = F.hit (.point p) ↔ _
  exact F.hit_injective.eq_iff

theorem hit_none_iff (h : Hit) : F.hit h = .none ↔ h = .none :=
  by
    change F.hit h = F.hit .none ↔ _
    exact F.hit_injective.eq_iff

theorem pathCheck_map (p : Path) : pathCheck (F.path p) = pathCheck p := by
  apply Bool.eq_iff_iff.mpr
  rcases p with _ | ⟨a,p⟩
  · simp [path,pathCheck]
  rcases p with _ | ⟨b,p⟩
  · simp [path,pathCheck]
  rcases p with _ | ⟨c,p⟩
  · simp only [path,List.map_cons,List.map_nil,pathCheck_two,F.axial_points]
  rcases p with _ | ⟨d,p⟩
  · simp only [path,List.map_cons,List.map_nil,pathCheck_three,F.axial_points,
      F.intersection_points,F.hit_point_iff]
  rcases p with _ | ⟨e,p⟩
  · simp only [path,List.map_cons,List.map_nil,pathCheck_four,F.axial_points,
      F.intersection_points,F.hit_point_iff,F.hit_none_iff]
  · simp [path,pathCheck]

#print axioms pathCheck_map

theorem ends_map (p : Path) (hne : p ≠ []) :
    ends (F.path p) = (ends p).map F.point := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons a p =>
      simp only [ends,path,List.map_cons,List.map_nil,List.headD_cons,
        List.getLastD_cons,List.getLastD_map]

theorem pairSafe_map (p q : Path) (hp : p ≠ []) (hq : q ≠ []) :
    pairSafe (F.path p) (F.path q) = pairSafe p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairSafe,F.segments_map,List.all_eq_true,List.mem_map,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [F.intersection_map]
  cases hh : intersection s t with
  | none => simp [hit]
  | overlap => simp [hit]
  | point x =>
      simp [hit,F.ends_map p hp,F.ends_map q hq,←List.map_append,F.point_injective.eq_iff]

theorem contact_map (p q : Path) :
    contact (F.path p) (F.path q) = contact p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [contact,F.segments_map,List.any_eq_true,List.mem_map,
    exists_exists_and_eq_and]
  simp only [F.intersection_map,bne_iff_ne,ne_eq,F.hit_none_iff]

theorem path_getD (ps : List Path) (i : Nat) :
    (ps.map F.path).getD i [] = F.path (ps.getD i []) := List.getD_map ps [] F.path

theorem drawingCheck_map {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : drawingCheck (ps.map F.path) es = true := by
  have paths : ps.all pathCheck = true := by
    have h' := h
    simp only [drawingCheck,Bool.and_eq_true] at h'
    exact h'.1
  simp only [drawingCheck,Bool.and_eq_true,List.length_map,List.all_eq_true] at h ⊢
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [F.pathCheck_map]
    exact h.1 q hq
  · intro i hi j hj
    by_cases hij : i < j
    · have pi := List.all_eq_true.mp paths (ps.getD i []) (by
        rw [List.getD_eq_getElem ps [] (List.mem_range.mp hi)]
        exact List.getElem_mem _)
      have pj := List.all_eq_true.mp paths (ps.getD j []) (by
        rw [List.getD_eq_getElem ps [] (List.mem_range.mp hj)]
        exact List.getElem_mem _)
      have ni : ps.getD i [] ≠ [] := by intro he; rw [he] at pi; simp [pathCheck] at pi
      have nj : ps.getD j [] ≠ [] := by intro he; rw [he] at pj; simp [pathCheck] at pj
      simpa only [if_pos hij,F.path_getD,F.pairSafe_map _ _ ni nj,F.contact_map]
        using h.2 i hi j hj
    · simp only [if_neg hij]

def affine (sx sy tx ty : Int) (hx : 0 < sx) (hy : 0 < sy) : IncreasingCoordinates where
  x := fun z => sx*z+tx
  y := fun z => sy*z+ty
  x_strict := fun _ _ h => Int.add_lt_add_right (Int.mul_lt_mul_of_pos_left h hx) tx
  y_strict := fun _ _ h => Int.add_lt_add_right (Int.mul_lt_mul_of_pos_left h hy) ty

theorem checked_trace_map {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v : Fin ps.length) (p : Point) :
    F.point p ∈ ((checkedRepresentation (F.drawingCheck_map h)).path
      ⟨v.val,by simpa using v.isLt⟩).piece.trace ↔
      p ∈ ((checkedRepresentation h).path v).piece.trace := by
  change F.point p ∈ (drawingWitness (F.drawingCheck_map h)
    ⟨v.val,by simpa using v.isLt⟩).grid.piece.trace ↔
      p ∈ (drawingWitness h v).grid.piece.trace
  rw [(drawingWitness (F.drawingCheck_map h) ⟨v.val,by simpa using v.isLt⟩).trace_iff,
    (drawingWitness h v).trace_iff]
  rw [F.path_getD,F.segments_map]
  simp only [List.mem_map,exists_exists_and_eq_and,segment,F.onBox_map]

#print axioms pairSafe_map
#print axioms contact_map
#print axioms drawingCheck_map
#print axioms checked_trace_map

end IncreasingCoordinates
end CPGCoordinateCertificate
