import SegmentIntersectionComplete
import PathConstruction

/-! Extract coordinate lists from arbitrary realized simple grid paths with
at most three segments. This is the converse direction of PathConstruction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate
open CPGSegmentDirections CPGPolyline

structure PathDescription (A : Piece) (p : Path) : Prop where
  checked : pathCheck p = true
  start_eq : A.start = p.headD (0,0)
  finish_eq : A.finish = p.getLastD (0,0)
  trace_iff : ∀ x, x ∈ A.trace ↔ ∃ s ∈ segments p, onBox s.1 s.2 x
  direction_iff : ∀ x d, d ∈ A.dirs x ↔ ∃ s ∈ segments p, d ∈ directions s.1 s.2 x

theorem realized_positive {A : Piece} {k : Nat} (h : Realized A k) : 0 < k := by
  induction h with
  | segment => decide
  | append _ _ _ _ ihA ihB => omega

theorem description_one {A : Piece} {k : Nat} (h : Realized A k) (hk : k = 1) :
    ∃ a b, PathDescription A [a,b] := by
  cases h with
  | segment a b hne axis =>
    refine ⟨a,b,⟨(pathCheck_two a b).mpr (axial_of_properties a b hne axis),rfl,rfl,?_,?_⟩⟩
    · intro x
      simp [segmentPiece,segments]
    · intro x d
      simp [segmentPiece,segments]
  | append hA hB join single =>
    have h₁ := realized_positive hA
    have h₂ := realized_positive hB
    omega

namespace PathDescription

theorem cross_single {A B : Piece} {p q : Path}
    (DA : PathDescription A p) (DB : PathDescription B q)
    (single : ∀ x, x ∈ A.trace → x ∈ B.trace → x = A.finish)
    (s t : Segment) (hs : s ∈ segments p) (ht : t ∈ segments q)
    (x : Point) (hx : onBox s.1 s.2 x) (hy : onBox t.1 t.2 x) :
    x = A.finish :=
  single x ((DA.trace_iff x).mpr ⟨s,hs,hx⟩) ((DB.trace_iff x).mpr ⟨t,ht,hy⟩)

theorem append_two {A B : Piece} {a b c : Point}
    (DA : PathDescription A [a,b]) (DB : PathDescription B [b,c])
    (join : A.finish = B.start)
    (single : ∀ x, x ∈ A.trace → x ∈ B.trace → x = A.finish) :
    PathDescription (A.append B join single) [a,b,c] := by
  have hab := (pathCheck_two a b).mp DA.checked
  have hbc := (pathCheck_two b c).mp DB.checked
  have hit : intersection (a,b) (b,c) = .point b := by
    apply intersection_of_single (a,b) (b,c) hab hbc b
    · simp [onBox]
    · intro x hx hy
      exact (DA.cross_single DB single (a,b) (b,c) (by simp [segments])
        (by simp [segments]) x hx hy).trans DA.finish_eq
  refine ⟨(pathCheck_three a b c).mpr ⟨hab,hbc,hit⟩,DA.start_eq,DB.finish_eq,?_,?_⟩
  · intro x
    change (x ∈ A.trace ∨ x ∈ B.trace) ↔ _
    rw [DA.trace_iff,DB.trace_iff]
    simp [segments]
  · intro x d
    change d ∈ A.dirs x ∪ B.dirs x ↔ _
    rw [Finset.mem_union,DA.direction_iff,DB.direction_iff]
    simp [segments]

end PathDescription

theorem description_two {A : Piece} {k : Nat} (h : Realized A k) (hk : k = 2) :
    ∃ a b c, PathDescription A [a,b,c] := by
  cases h with
  | segment => contradiction
  | @append A B k l hA hB join single =>
    have h₁ := realized_positive hA
    have h₂ := realized_positive hB
    obtain ⟨a,b,DA⟩ := description_one hA (by omega)
    obtain ⟨b',c,DB⟩ := description_one hB (by omega)
    have same : b = b' := DA.finish_eq.symm.trans (join.trans DB.start_eq)
    subst b'
    exact ⟨a,b,c,DA.append_two DB join single⟩

namespace PathDescription

theorem append_one_two {A B : Piece} {a b c d : Point}
    (DA : PathDescription A [a,b]) (DB : PathDescription B [b,c,d])
    (join : A.finish = B.start)
    (single : ∀ x, x ∈ A.trace → x ∈ B.trace → x = A.finish) :
    PathDescription (A.append B join single) [a,b,c,d] := by
  have hab := (pathCheck_two a b).mp DA.checked
  obtain ⟨hbc,hcd,hit₂⟩ := (pathCheck_three b c d).mp DB.checked
  have hit₁ : intersection (a,b) (b,c) = .point b := by
    apply intersection_of_single (a,b) (b,c) hab hbc b
    · simp [onBox]
    · intro x hx hy
      exact (DA.cross_single DB single (a,b) (b,c) (by simp [segments])
        (by simp [segments]) x hx hy).trans DA.finish_eq
  have separate : intersection (a,b) (c,d) = .none := by
    apply intersection_of_disjoint (a,b) (c,d) hab hcd
    rintro x ⟨hx,hy⟩
    have same : x = b := (DA.cross_single DB single (a,b) (c,d) (by simp [segments])
      (by simp [segments]) x hx hy).trans DA.finish_eq
    subst x
    have bad : b = c := (intersection_point_iff (b,c) (c,d) hbc hcd c hit₂ b).mp
      ⟨by simp [onBox],hy⟩
    exact (axial_properties b c hbc).1 bad
  refine ⟨(pathCheck_four a b c d).mpr ⟨hab,hbc,hcd,hit₁,separate,hit₂⟩,
    DA.start_eq,DB.finish_eq,?_,?_⟩
  · intro x
    change (x ∈ A.trace ∨ x ∈ B.trace) ↔ _
    rw [DA.trace_iff,DB.trace_iff]
    simp [segments,or_assoc]
  · intro x e
    change e ∈ A.dirs x ∪ B.dirs x ↔ _
    rw [Finset.mem_union,DA.direction_iff,DB.direction_iff]
    simp [segments,or_assoc]

theorem append_two_one {A B : Piece} {a b c d : Point}
    (DA : PathDescription A [a,b,c]) (DB : PathDescription B [c,d])
    (join : A.finish = B.start)
    (single : ∀ x, x ∈ A.trace → x ∈ B.trace → x = A.finish) :
    PathDescription (A.append B join single) [a,b,c,d] := by
  obtain ⟨hab,hbc,hit₁⟩ := (pathCheck_three a b c).mp DA.checked
  have hcd := (pathCheck_two c d).mp DB.checked
  have hit₂ : intersection (b,c) (c,d) = .point c := by
    apply intersection_of_single (b,c) (c,d) hbc hcd c
    · simp [onBox]
    · intro x hx hy
      exact (DA.cross_single DB single (b,c) (c,d) (by simp [segments])
        (by simp [segments]) x hx hy).trans DA.finish_eq
  have separate : intersection (a,b) (c,d) = .none := by
    apply intersection_of_disjoint (a,b) (c,d) hab hcd
    rintro x ⟨hx,hy⟩
    have same : x = c := (DA.cross_single DB single (a,b) (c,d) (by simp [segments])
      (by simp [segments]) x hx hy).trans DA.finish_eq
    subst x
    have bad : c = b := (intersection_point_iff (a,b) (b,c) hab hbc b hit₁ c).mp
      ⟨hx,by simp [onBox]⟩
    exact (axial_properties b c hbc).1 bad.symm
  refine ⟨(pathCheck_four a b c d).mpr ⟨hab,hbc,hcd,hit₁,separate,hit₂⟩,
    DA.start_eq,DB.finish_eq,?_,?_⟩
  · intro x
    change (x ∈ A.trace ∨ x ∈ B.trace) ↔ _
    rw [DA.trace_iff,DB.trace_iff]
    simp [segments,or_assoc]
  · intro x e
    change e ∈ A.dirs x ∪ B.dirs x ↔ _
    rw [Finset.mem_union,DA.direction_iff,DB.direction_iff]
    simp [segments,or_assoc]

end PathDescription

theorem description_three {A : Piece} {k : Nat} (h : Realized A k) (hk : k = 3) :
    ∃ a b c d, PathDescription A [a,b,c,d] := by
  cases h with
  | segment => contradiction
  | @append A B k l hA hB join single =>
    have h₁ := realized_positive hA
    have h₂ := realized_positive hB
    have cases : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by omega
    rcases cases with ⟨hk,hl⟩|⟨hk,hl⟩
    · obtain ⟨a,b,DA⟩ := description_one hA hk
      obtain ⟨b',c,d,DB⟩ := description_two hB hl
      have same : b = b' := DA.finish_eq.symm.trans (join.trans DB.start_eq)
      subst b'
      exact ⟨a,b,c,d,DA.append_one_two DB join single⟩
    · obtain ⟨a,b,c,DA⟩ := description_two hA hk
      obtain ⟨c',d,DB⟩ := description_one hB hl
      have same : c = c' := DA.finish_eq.symm.trans (join.trans DB.start_eq)
      subst c'
      exact ⟨a,b,c,d,DA.append_two_one DB join single⟩

theorem realized_description {A : Piece} {k : Nat} (h : Realized A k) (hk : k ≤ 3) :
    ∃ p : Path, PathDescription A p ∧ p.length = k+1 := by
  have hpos := realized_positive h
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl|rfl|rfl
  · obtain ⟨a,b,D⟩ := description_one h rfl
    exact ⟨[a,b],D,rfl⟩
  · obtain ⟨a,b,c,D⟩ := description_two h rfl
    exact ⟨[a,b,c],D,rfl⟩
  · obtain ⟨a,b,c,d,D⟩ := description_three h rfl
    exact ⟨[a,b,c,d],D,rfl⟩

#print axioms description_one
#print axioms description_two
#print axioms description_three
#print axioms realized_description

end CPGCoordinateCertificate
