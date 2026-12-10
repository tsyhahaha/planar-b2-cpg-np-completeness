import SegmentDirections
import Mathlib.Tactic

/-! Quantitative isolation for thickened, scaled integer segment boxes.
This supplies a clearance argument for future template perturbations; it does
not assume that a sufficiently large scale automatically preserves a drawing. -/

set_option autoImplicit false

namespace CPGIntegerRouteClearance
open CPGSegmentDirections

def NearInterval (S R l h q : Int) : Prop := S*l-R ≤ q ∧ q ≤ S*h+R

theorem interval_overlap {S R l h l' h' q : Int}
    (hR : 0 ≤ R) (hS : 2*R < S) (hl : l ≤ h) (hl' : l' ≤ h')
    (a : NearInterval S R l h q) (b : NearInterval S R l' h' q) :
    max l l' ≤ min h h' := by
  have hp : 0 < S := by omega
  have hcross : l ≤ h' := by
    by_contra hn
    have hi : h'+1 ≤ l := by omega
    have hm := mul_le_mul_of_nonneg_left hi hp.le
    unfold NearInterval at a b
    nlinarith
  have hcross' : l' ≤ h := by
    by_contra hn
    have hi : h+1 ≤ l' := by omega
    have hm := mul_le_mul_of_nonneg_left hi hp.le
    unfold NearInterval at a b
    nlinarith
  omega

theorem near_intersection {S R l h l' h' q : Int}
    (a : NearInterval S R l h q) (b : NearInterval S R l' h' q) :
    NearInterval S R (max l l') (min h h') q := by
  constructor
  · rcases le_total l l' with hi|hi
    · simpa only [max_eq_right hi] using b.1
    · simpa only [max_eq_left hi] using a.1
  · rcases le_total h h' with hi|hi
    · simpa only [min_eq_left hi] using a.2
    · simpa only [min_eq_right hi] using b.2

def Tube (S R : Int) (a b q : Point) : Prop :=
  NearInterval S R (min a.1 b.1) (max a.1 b.1) q.1 ∧
  NearInterval S R (min a.2 b.2) (max a.2 b.2) q.2

def lower (a b c d : Point) : Point :=
  (max (min a.1 b.1) (min c.1 d.1),max (min a.2 b.2) (min c.2 d.2))

def upper (a b c d : Point) : Point :=
  (min (max a.1 b.1) (max c.1 d.1),min (max a.2 b.2) (max c.2 d.2))

theorem original_corners {S R : Int} (hR : 0 ≤ R) (hS : 2*R < S)
    (a b c d q : Point) (ha : Tube S R a b q) (hb : Tube S R c d q) :
    (onBox a b (lower a b c d) ∧ onBox c d (lower a b c d)) ∧
    (onBox a b (upper a b c d) ∧ onBox c d (upper a b c d)) := by
  have hx := interval_overlap hR hS (min_le_max : min a.1 b.1 ≤ max a.1 b.1)
    (min_le_max : min c.1 d.1 ≤ max c.1 d.1) ha.1 hb.1
  have hy := interval_overlap hR hS (min_le_max : min a.2 b.2 ≤ max a.2 b.2)
    (min_le_max : min c.2 d.2 ≤ max c.2 d.2) ha.2 hb.2
  simp only [onBox,lower,upper]
  omega

theorem tubes_meet_original {S R : Int} (hR : 0 ≤ R) (hS : 2*R < S)
    (a b c d q : Point) (ha : Tube S R a b q) (hb : Tube S R c d q) :
    ∃ p : Point, onBox a b p ∧ onBox c d p :=
  ⟨lower a b c d,(original_corners hR hS a b c d q ha hb).1⟩

def NearPoint (S R : Int) (p q : Point) : Prop :=
  S*p.1-R ≤ q.1 ∧ q.1 ≤ S*p.1+R ∧ S*p.2-R ≤ q.2 ∧ q.2 ≤ S*p.2+R

theorem tubes_localized {S R : Int} (hR : 0 ≤ R) (hS : 2*R < S)
    (a b c d p q : Point) (single : ∀ z, onBox a b z → onBox c d z → z = p)
    (ha : Tube S R a b q) (hb : Tube S R c d q) : NearPoint S R p q := by
  have hc := original_corners hR hS a b c d q ha hb
  have hl := single _ hc.1.1 hc.1.2
  have hu := single _ hc.2.1 hc.2.2
  have hlx := congrArg Prod.fst hl
  have hly := congrArg Prod.snd hl
  have hux := congrArg Prod.fst hu
  have huy := congrArg Prod.snd hu
  dsimp only [lower,upper] at hlx hly hux huy
  have hx := near_intersection ha.1 hb.1
  have hy := near_intersection ha.2 hb.2
  rw [hlx,hux] at hx
  rw [hly,huy] at hy
  exact ⟨hx.1,hx.2,hy.1,hy.2⟩

theorem tubes_disjoint {S R : Int} (hR : 0 ≤ R) (hS : 2*R < S)
    (a b c d : Point) (h : ∀ p, ¬(onBox a b p ∧ onBox c d p)) :
    ∀ q, ¬(Tube S R a b q ∧ Tube S R c d q) := by
  rintro q ⟨ha,hb⟩
  obtain ⟨p,hp⟩ := tubes_meet_original hR hS a b c d q ha hb
  exact h p hp

#print axioms interval_overlap
#print axioms tubes_meet_original
#print axioms tubes_localized
#print axioms tubes_disjoint

end CPGIntegerRouteClearance
