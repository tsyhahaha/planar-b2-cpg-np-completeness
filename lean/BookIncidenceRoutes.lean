import BookClauseSeparation
import SegmentIntersectionComplete
import PathPairSoundness

/-! Actual original-clause incidence routes in the doubled integer book
layout. Variable-box implication routes and template substitution are separate
remaining obligations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookCoordinates.Clause
open CPGCoordinateCertificate CPGSegmentDirections

def center2 (c : Clause) (M m : Int) : Int :=
  if c.two then c.lx M m+c.rx M m else 2*c.mx M

def route (c : Clause) (M m x : Int) : Path :=
  if 2*x = c.center2 M m then [(2*x,2),(c.center2 M m,2*c.level m)]
  else [(2*x,2),(2*x,2*c.level m),(c.center2 M m,2*c.level m)]

def DoubleLeg (c : Clause) (M m x : Int) : Prop :=
  x = 2*c.lx M m ∨ x = 2*c.rx M m ∨ (c.two = false ∧ x = 2*c.mx M)

def DoubleInk (c : Clause) (M m : Int) (p : Int × Int) : Prop :=
  2*c.lx M m ≤ p.1 ∧ p.1 ≤ 2*c.rx M m ∧ 2 ≤ p.2 ∧ p.2 ≤ 2*c.level m ∧
    (p.2 = 2*c.level m ∨ c.DoubleLeg M m p.1)

theorem lr_order {c : Clause} {M m : Int} (hc : c.Valid m)
    (hm : 0 < M) (hh : 0 < c.level m) (hh' : c.level m < M) :
    c.lx M m < c.rx M m := clause_span hm hc.2.2.1 hh hh'

theorem center2_order {c : Clause} {M m : Int} (hc : c.Valid m)
    (hm : 0 < M) (hh : 0 < c.level m) (hh' : c.level m < M) :
    2*c.lx M m < c.center2 M m ∧ c.center2 M m < 2*c.rx M m := by
  have hlr := lr_order hc hm hh hh'
  cases ht : c.two
  · have order := middle_order hc ht hm hh hh'
    simp only [center2,ht,Bool.false_eq_true,if_false]
    omega
  · simp only [center2,ht,if_true]
    omega

theorem leg_bounds {c : Clause} {M m x : Int} (hc : c.Valid m)
    (hm : 0 < M) (hh : 0 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) : c.lx M m ≤ x ∧ x ≤ c.rx M m := by
  have hlr := lr_order hc hm hh hh'
  rcases hx with rfl|rfl|⟨ht,rfl⟩
  · omega
  · omega
  · have order := middle_order hc ht hm hh hh'
    omega

theorem route_check (c : Clause) (M m x : Int) (hh : 1 < c.level m) :
    pathCheck (c.route M m x) = true := by
  have hab : axial ((2*x,2),(2*x,2*c.level m)) = true := by
    apply axial_of_properties
    · intro he
      have := congrArg Prod.snd he
      dsimp at this
      omega
    · exact Or.inl rfl
  by_cases hc : 2*x = c.center2 M m
  · simp only [route,if_pos hc]
    apply (pathCheck_two _ _).mpr
    simpa only [hc] using hab
  · have hbc : axial ((2*x,2*c.level m),(c.center2 M m,2*c.level m)) = true := by
      apply axial_of_properties
      · intro he
        exact hc (congrArg Prod.fst he)
      · exact Or.inr rfl
    simp only [route,if_neg hc]
    apply (pathCheck_three _ _ _).mpr
    refine ⟨hab,hbc,?_⟩
    apply intersection_of_single _ _ hab hbc (2*x,2*c.level m)
    · simp [onBox]
    · intro p hp hq
      simp only [onBox,min_self,max_self] at hp hq
      apply Prod.ext <;> dsimp <;> omega

theorem route_trace (c : Clause) (M m x : Int) (hh : 1 < c.level m) (p : Int × Int) :
    (∃ s ∈ segments (c.route M m x), onBox s.1 s.2 p) ↔
      (p.1 = 2*x ∧ 2 ≤ p.2 ∧ p.2 ≤ 2*c.level m) ∨
      (p.2 = 2*c.level m ∧ min (2*x) (c.center2 M m) ≤ p.1 ∧
        p.1 ≤ max (2*x) (c.center2 M m)) := by
  by_cases hc : 2*x = c.center2 M m
  · simp [route,hc,segments,onBox]
    omega
  · simp [route,hc,segments,onBox]
    omega

theorem route_in_ink {c : Clause} {M m x : Int} (hc : c.Valid m)
    (hm : 0 < M) (hh : 1 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) (p : Int × Int)
    (hp : ∃ s ∈ segments (c.route M m x), onBox s.1 s.2 p) :
    c.DoubleInk M m p := by
  have hx' := leg_bounds hc hm (by omega) hh' hx
  have center := center2_order hc hm (by omega) hh'
  rcases (route_trace c M m x hh p).mp hp with h|h
  · rcases h with ⟨hpx,hlo,hhi⟩
    refine ⟨by omega,by omega,hlo,hhi,Or.inr ?_⟩
    rcases hx with hx|hx|⟨ht,hx⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨ht,by omega⟩)
  · unfold DoubleInk
    exact ⟨by omega,by omega,by omega,by omega,Or.inl h.1⟩

theorem doubleInk_floor {c : Clause} {M m : Int} {p : Int × Int}
    (h : c.DoubleInk M m p) : c.Ink M m (p.1/2,p.2/2) := by
  rcases h with ⟨hx,hx',hy,hy',ht⟩
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rcases ht with ht|ht
  · exact Or.inl (by omega)
  · right
    rcases ht with ht|ht|⟨hfalse,ht⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨hfalse,by omega⟩)

theorem different_clauses_separate {c d : Clause} {M m x y : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hm : 0 < M)
    (hc0 : 1 < c.level m) (hcM : c.level m < M)
    (hd0 : 1 < d.level m) (hdM : d.level m < M)
    (hx : c.Leg M m x) (hy : d.Leg M m y)
    (hne : c.index ≠ d.index) (hl : c.Laminar d) :
    ∀ s ∈ segments (c.route M m x), ∀ t ∈ segments (d.route M m y),
      intersection s t = .none := by
  intro s hs t ht
  apply intersection_of_disjoint s t
    (pathCheck_axial (route_check c M m x hc0) s hs)
    (pathCheck_axial (route_check d M m y hd0) t ht)
  rintro p ⟨hp,hq⟩
  have hci := doubleInk_floor (route_in_ink hc hm hc0 hcM hx p ⟨s,hs,hp⟩)
  have hdi := doubleInk_floor (route_in_ink hd hm hd0 hdM hy p ⟨t,ht,hq⟩)
  exact ink_disjoint hc hd hm (by omega) hcM (by omega) hdM hne hl (p.1/2,p.2/2) ⟨hci,hdi⟩

theorem bar_intervals_single {c : Clause} {M m x y u : Int}
    (hc : c.Valid m) (hm : 0 < M) (hh : 0 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) (hy : c.Leg M m y) (hne : x ≠ y)
    (hxu : min (2*x) (c.center2 M m) ≤ u ∧ u ≤ max (2*x) (c.center2 M m))
    (hyu : min (2*y) (c.center2 M m) ≤ u ∧ u ≤ max (2*y) (c.center2 M m)) :
    u = c.center2 M m := by
  have center := center2_order hc hm hh hh'
  rcases hx with hx|hx|⟨htx,hx⟩ <;> rcases hy with hy|hy|⟨hty,hy⟩ <;>
    subst x <;> subst y <;> cases ht : c.two <;> simp_all [center2] <;> omega

theorem same_clause_single {c : Clause} {M m x y : Int}
    (hc : c.Valid m) (hm : 0 < M) (hh : 1 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) (hy : c.Leg M m y) (hne : x ≠ y)
    (p : Int × Int)
    (hp : ∃ s ∈ segments (c.route M m x), onBox s.1 s.2 p)
    (hq : ∃ s ∈ segments (c.route M m y), onBox s.1 s.2 p) :
    p = (c.center2 M m,2*c.level m) := by
  have hp' := (route_trace c M m x hh p).mp hp
  have hq' := (route_trace c M m y hh p).mp hq
  have hpx : min (2*x) (c.center2 M m) ≤ p.1 ∧ p.1 ≤ max (2*x) (c.center2 M m) := by
    rcases hp' with hp'|hp'
    · rw [hp'.1]
      exact ⟨min_le_left _ _,le_max_left _ _⟩
    · exact hp'.2
  have hqx : min (2*y) (c.center2 M m) ≤ p.1 ∧ p.1 ≤ max (2*y) (c.center2 M m) := by
    rcases hq' with hq'|hq'
    · rw [hq'.1]
      exact ⟨min_le_left _ _,le_max_left _ _⟩
    · exact hq'.2
  have hpy : p.2 = 2*c.level m := by
    rcases hp' with hp'|hp' <;> rcases hq' with hq'|hq' <;> omega
  exact Prod.ext (bar_intervals_single hc hm (by omega) hh' hx hy hne hpx hqx) hpy

theorem center_on_route (c : Clause) (M m x : Int) (hh : 1 < c.level m) :
    ∃ s ∈ segments (c.route M m x),
      onBox s.1 s.2 (c.center2 M m,2*c.level m) := by
  apply (route_trace c M m x hh _).mpr
  exact Or.inr ⟨rfl,min_le_right _ _,le_max_right _ _⟩

theorem same_clause_intersections {c : Clause} {M m x y : Int}
    (hc : c.Valid m) (hm : 0 < M) (hh : 1 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) (hy : c.Leg M m y) (hne : x ≠ y) :
    ∀ s ∈ segments (c.route M m x), ∀ t ∈ segments (c.route M m y),
      intersection s t = .none ∨ intersection s t = .point (c.center2 M m,2*c.level m) := by
  intro s hs t ht
  have sax := pathCheck_axial (route_check c M m x hh) s hs
  have tax := pathCheck_axial (route_check c M m y hh) t ht
  cases hit : intersection s t with
  | none => exact Or.inl rfl
  | point p =>
    have hp := (intersection_point_iff s t sax tax p hit p).mpr rfl
    have same := same_clause_single hc hm hh hh' hx hy hne p ⟨s,hs,hp.1⟩ ⟨t,ht,hp.2⟩
    exact Or.inr (congrArg Hit.point same)
  | overlap =>
    obtain ⟨p,d,hd,he⟩ := overlap_common_direction s t sax tax hit
    have h₁ := (Finset.mem_filter.mp hd).2
    have h₂ := (Finset.mem_filter.mp he).2
    have e₁ := same_clause_single hc hm hh hh' hx hy hne p ⟨s,hs,h₁.1⟩ ⟨t,ht,h₂.1⟩
    have e₂ := same_clause_single hc hm hh hh' hx hy hne (step p d) ⟨s,hs,h₁.2⟩ ⟨t,ht,h₂.2⟩
    exact False.elim (step_ne p d (e₂.trans e₁.symm))

#print axioms route_check
#print axioms route_in_ink
#print axioms doubleInk_floor
#print axioms different_clauses_separate
#print axioms same_clause_single
#print axioms same_clause_intersections

end CPGBookCoordinates.Clause
