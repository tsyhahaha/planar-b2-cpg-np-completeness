import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
Integer unit directions actually used by an axis-parallel segment.
This is part of the geometric extraction, rather than an assumed charge bound.
Directions 0,1,2,3 are east,north,west,south respectively.
-/

set_option autoImplicit false

namespace CPGSegmentDirections

abbrev Point := Int × Int

def onBox (a b p : Point) : Prop :=
  min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
  min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

instance (a b p : Point) : Decidable (onBox a b p) := by
  unfold onBox
  infer_instance

def step (p : Point) (d : Fin 4) : Point :=
  match d.val with
  | 0 => (p.1+1,p.2)
  | 1 => (p.1,p.2+1)
  | 2 => (p.1-1,p.2)
  | _ => (p.1,p.2-1)

def directions (a b p : Point) : Finset (Fin 4) :=
  Finset.univ.filter (fun d => onBox a b p ∧ onBox a b (step p d))

theorem east_endpoint (x y t : Int) (ht : x < t) :
    directions (x,y) (t,y) (x,y) = {0} := by
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_left ht.le,max_eq_right ht.le] <;> omega

theorem west_endpoint (x y t : Int) (ht : t < x) :
    directions (x,y) (t,y) (x,y) = {2} := by
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_right ht.le,max_eq_left ht.le] <;> omega

theorem north_endpoint (x y t : Int) (ht : y < t) :
    directions (x,y) (x,t) (x,y) = {1} := by
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_left ht.le,max_eq_right ht.le] <;> omega

theorem south_endpoint (x y t : Int) (ht : t < y) :
    directions (x,y) (x,t) (x,y) = {3} := by
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_right ht.le,max_eq_left ht.le] <;> omega

theorem horizontal_interior (x y t p : Int) (hleft : x < p) (hright : p < t) :
    directions (x,y) (t,y) (p,y) = {0,2} := by
  have ht : x ≤ t := by omega
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_left ht,max_eq_right ht] <;> omega

theorem vertical_interior (x y t p : Int) (hleft : y < p) (hright : p < t) :
    directions (x,y) (x,t) (x,p) = {1,3} := by
  have ht : y ≤ t := by omega
  apply Finset.ext
  intro d
  fin_cases d <;>
    simp [directions,onBox,step,min_eq_left ht,max_eq_right ht] <;> omega

theorem directions_symm (a b p : Point) : directions a b p = directions b a p := by
  simp [directions,onBox,min_comm,max_comm]

theorem endpoint_card (a b : Point) (hne : a ≠ b)
    (haxis : a.1 = b.1 ∨ a.2 = b.2) : (directions a b a).card = 1 := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨s,t⟩
  rcases haxis with h | h
  · change x = s at h
    subst s
    have ht : y ≠ t := by intro e; exact hne (by simp [e])
    rcases lt_or_gt_of_ne ht with hl | hr
    · rw [north_endpoint x y t hl]
      simp
    · rw [south_endpoint x y t hr]
      simp
  · change y = t at h
    subst t
    have hs : x ≠ s := by intro e; exact hne (by simp [e])
    rcases lt_or_gt_of_ne hs with hl | hr
    · rw [east_endpoint x y s hl]
      simp
    · rw [west_endpoint x y s hr]
      simp

theorem interior_card (a b p : Point) (hne : a ≠ b)
    (haxis : a.1 = b.1 ∨ a.2 = b.2) (hon : onBox a b p)
    (hpa : p ≠ a) (hpb : p ≠ b) : (directions a b p).card = 2 := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨s,t⟩
  rcases p with ⟨u,v⟩
  rcases haxis with h | h
  · change x = s at h
    subst s
    have hu : u = x := by simp only [onBox,min_self,max_self] at hon; omega
    subst u
    have hy : v ≠ y := by intro e; exact hpa (by simp [e])
    have ht : v ≠ t := by intro e; exact hpb (by simp [e])
    have hyt : y ≠ t := by intro e; exact hne (by simp [e])
    rcases lt_or_gt_of_ne hyt with hl | hr
    · simp only [onBox,min_self,max_self,
        min_eq_left hl.le,max_eq_right hl.le] at hon
      rw [vertical_interior x y t v (by omega) (by omega)]
      decide
    · simp only [onBox,min_self,max_self,
        min_eq_right hr.le,max_eq_left hr.le] at hon
      rw [directions_symm,vertical_interior x t y v (by omega) (by omega)]
      decide
  · change y = t at h
    subst t
    have hv : v = y := by simp only [onBox,min_self,max_self] at hon; omega
    subst v
    have hx : u ≠ x := by intro e; exact hpa (by simp [e])
    have hs : u ≠ s := by intro e; exact hpb (by simp [e])
    have hxs : x ≠ s := by intro e; exact hne (by simp [e])
    rcases lt_or_gt_of_ne hxs with hl | hr
    · simp only [onBox,min_self,max_self,
        min_eq_left hl.le,max_eq_right hl.le] at hon
      rw [horizontal_interior x y s u (by omega) (by omega)]
      decide
    · simp only [onBox,min_self,max_self,
        min_eq_right hr.le,max_eq_left hr.le] at hon
      rw [directions_symm,horizontal_interior s y x u (by omega) (by omega)]
      decide

theorem step_ne (p : Point) (d : Fin 4) : step p d ≠ p := by
  rcases p with ⟨x,y⟩
  fin_cases d <;> simp [step,Prod.mk.injEq]

theorem directions_disjoint_of_single_contact (a b c d p : Point)
    (hsingle : ∀ u v, onBox a b u → onBox c d u →
      onBox a b v → onBox c d v → u = v) :
    Disjoint (directions a b p) (directions c d p) := by
  apply Finset.disjoint_left.mpr
  intro r hab hcd
  have ha := (Finset.mem_filter.mp hab).2
  have hc := (Finset.mem_filter.mp hcd).2
  have same := hsingle p (step p r) ha.1 hc.1 ha.2 hc.2
  exact step_ne p r same.symm

theorem directions_empty_of_off (a b p : Point) (hoff : ¬onBox a b p) :
    directions a b p = ∅ := by simp [directions,hoff]

theorem onBox_direction_card (a b p : Point) (hne : a ≠ b)
    (haxis : a.1 = b.1 ∨ a.2 = b.2) (hon : onBox a b p) :
    (directions a b p).card = if p = a ∨ p = b then 1 else 2 := by
  by_cases hpa : p = a
  · subst p
    simp [endpoint_card a b hne haxis]
  · by_cases hpb : p = b
    · subst p
      rw [directions_symm]
      have ha : b.1 = a.1 ∨ b.2 = a.2 := haxis.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)
      simp [endpoint_card b a (Ne.symm hne) ha]
    · simp [hpa,hpb,interior_card a b p hne haxis hon hpa hpb]

/-- Geometric data retained while concatenating actual segments. -/
structure Piece where
  start : Point
  finish : Point
  distinct : start ≠ finish
  trace : Set Point
  dirs : Point → Finset (Fin 4)
  start_mem : start ∈ trace
  finish_mem : finish ∈ trace
  off : ∀ p, p ∉ trace → dirs p = ∅
  card : ∀ p, p ∈ trace → (dirs p).card = if p = start ∨ p = finish then 1 else 2
  support : ∀ p r, r ∈ dirs p → p ∈ trace ∧ step p r ∈ trace

def segmentPiece (a b : Point) (hne : a ≠ b)
    (haxis : a.1 = b.1 ∨ a.2 = b.2) : Piece where
  start := a
  finish := b
  distinct := hne
  trace := {p | onBox a b p}
  dirs := directions a b
  start_mem := by simp [onBox]
  finish_mem := by simp [onBox]
  off := directions_empty_of_off a b
  card := fun p hp => onBox_direction_card a b p hne haxis hp
  support := fun _ _ hr => (Finset.mem_filter.mp hr).2

namespace Piece

theorem disjoint_at_join (A B : Piece)
    (single : ∀ p, p ∈ A.trace → p ∈ B.trace → p = A.finish) (p : Point) :
    Disjoint (A.dirs p) (B.dirs p) := by
  apply Finset.disjoint_left.mpr
  intro r ha hb
  have sa := A.support p r ha
  have sb := B.support p r hb
  have h1 := single p sa.1 sb.1
  have h2 := single (step p r) sa.2 sb.2
  exact step_ne p r (h2.trans h1.symm)

theorem union_card (A B : Piece) (join : A.finish = B.start)
    (single : ∀ p, p ∈ A.trace → p ∈ B.trace → p = A.finish)
    (p : Point) (hp : p ∈ A.trace ∪ B.trace) :
    (A.dirs p ∪ B.dirs p).card = if p = A.start ∨ p = B.finish then 1 else 2 := by
  classical
  rw [Finset.card_union_of_disjoint (disjoint_at_join A B single p)]
  by_cases ha : p ∈ A.trace
  · by_cases hb : p ∈ B.trace
    · have hpa := single p ha hb
      have hpb : p = B.start := hpa.trans join
      have hna : p ≠ A.start := by intro h; exact A.distinct (h.symm.trans hpa)
      have hnb : p ≠ B.finish := by intro h; exact B.distinct (hpb.symm.trans h)
      rw [A.card p ha,B.card p hb]
      rw [if_pos (Or.inr hpa),if_pos (Or.inl hpb),if_neg (not_or_intro hna hnb)]
    · have hna : p ≠ A.finish := by
        intro h
        apply hb
        simpa [h,join] using B.start_mem
      have hnb : p ≠ B.finish := by intro h; apply hb; simpa [h] using B.finish_mem
      rw [A.card p ha,B.off p hb]
      simp [hna,hnb]
  · have hb : p ∈ B.trace := hp.elim (fun h => False.elim (ha h)) id
    have hna : p ≠ A.start := by intro h; apply ha; simpa [h] using A.start_mem
    have hnb : p ≠ B.start := by
      intro h
      apply ha
      simpa [h,← join] using A.finish_mem
    rw [A.off p ha,B.card p hb]
    simp [hna,hnb]

def append (A B : Piece) (join : A.finish = B.start)
    (single : ∀ p, p ∈ A.trace → p ∈ B.trace → p = A.finish) : Piece where
  start := A.start
  finish := B.finish
  distinct := by
    intro h
    have shared : A.start ∈ B.trace := by simpa [h] using B.finish_mem
    exact A.distinct (single A.start A.start_mem shared)
  trace := A.trace ∪ B.trace
  dirs := fun p => A.dirs p ∪ B.dirs p
  start_mem := Or.inl A.start_mem
  finish_mem := Or.inr B.finish_mem
  off := by
    intro p hp
    have ha : p ∉ A.trace := fun h => hp (Or.inl h)
    have hb : p ∉ B.trace := fun h => hp (Or.inr h)
    simp [A.off p ha,B.off p hb]
  card := union_card A B join single
  support := by
    intro p r hr
    rcases Finset.mem_union.mp hr with h|h
    · have hs := A.support p r h
      exact ⟨Or.inl hs.1,Or.inl hs.2⟩
    · have hs := B.support p r h
      exact ⟨Or.inr hs.1,Or.inr hs.2⟩

end Piece

#print axioms endpoint_card
#print axioms horizontal_interior
#print axioms vertical_interior
#print axioms onBox_direction_card
#print axioms directions_disjoint_of_single_contact
#print axioms Piece.union_card
#print axioms Piece.append

end CPGSegmentDirections
