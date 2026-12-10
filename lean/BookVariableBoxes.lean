import BookSignedRoutes

/-! The low-height variable boxes in the actual doubled book coordinates.
Original-clause routes can enter a box only through an occurrence of that
variable. This is a geometric statement about all points of all segments. -/

set_option autoImplicit false

namespace CPGBookCoordinates
open CPGCoordinateCertificate CPGSegmentDirections

def VariableBox (M v : Int) (p : Int × Int) : Prop :=
  20*M*v-8*M ≤ p.1 ∧ p.1 ≤ 20*M*v+8*M ∧ -4 ≤ p.2 ∧ p.2 ≤ 4

theorem variable_boxes_disjoint {M v w : Int} (hm : 0 < M) (hne : v ≠ w)
    (p : Int × Int) : ¬ (VariableBox M v p ∧ VariableBox M w p) := by
  rintro ⟨⟨hl,hr,_,_⟩,⟨hl',hr',_,_⟩⟩
  rcases lt_or_gt_of_ne hne with h|h <;> nlinarith

namespace Clause

def LegAt (c : Clause) (M m v x : Int) : Prop :=
  (v = c.left ∧ x = c.lx M m) ∨ (v = c.right ∧ x = c.rx M m) ∨
    (c.two = false ∧ v = c.mid ∧ x = c.mx M)

theorem legAt_leg {c : Clause} {M m v x : Int} (h : c.LegAt M m v x) :
    c.Leg M m x := by
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨ht,_,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ht,h⟩)

theorem valid_level_large {c : Clause} {m : Int} (hc : c.Valid m) : 10 ≤ c.level m := by
  have hi := hc.1
  have hm := hc.2.1
  have hs := hc.2.2.1
  cases ht : c.two <;> simp only [level,height,span,ht,Bool.false_eq_true,if_false,if_true]
  all_goals nlinarith

theorem legAt_band {c : Clause} {M m v x : Int} (hm : 0 < M)
    (hh : 0 < c.level m) (hh' : c.level m < M) (h : c.LegAt M m v x) :
    10*M*v-3*M < x ∧ x < 10*M*v+3*M := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,rfl,rfl⟩
  all_goals simp only [lx,rx,mx,start,finish,middle]; constructor <;> omega

theorem routeOn_start (c : Clause) (M m x : Int) (hh : 1 < c.level m)
    (lower : Bool) : ∃ s ∈ segments (c.routeOn M m x lower),
      onBox s.1 s.2 (pagePoint lower (2*x,2)) := by
  apply (sheetPath_trace lower (c.route M m x) _).mpr
  rw [pagePoint_twice]
  exact (route_trace c M m x hh _).mpr (Or.inl ⟨rfl,le_rfl,by omega⟩)

theorem routeOn_boundary {c : Clause} {M m x y : Int} (hh : 1 < c.level m)
    (lower : Bool) :
    (∃ s ∈ segments (c.routeOn M m x lower),
      onBox s.1 s.2 (pagePoint lower (y,2))) ↔ y = 2*x := by
  unfold routeOn
  rw [sheetPath_trace,pagePoint_twice,route_trace c M m x hh]
  simp only [Prod.fst,Prod.snd]
  omega

theorem routeOn_low_strip {c : Clause} {M m x : Int} (hh : 3 ≤ c.level m)
    (lower : Bool) (p : Int × Int) (hl : -4 ≤ p.2) (hr : p.2 ≤ 4)
    (hp : ∃ s ∈ segments (c.routeOn M m x lower), onBox s.1 s.2 p) : p.1 = 2*x := by
  have h := (route_trace c M m x (by omega) (pagePoint lower p)).mp
    ((sheetPath_trace lower (c.route M m x) p).mp hp)
  cases lower <;> simp only [pagePoint,Bool.false_eq_true,if_false,if_true,
    HorizontalReflection.point] at h <;> rcases h with h|h <;> omega

theorem route_meets_box_same_variable {c : Clause} {M m v w x : Int}
    (hc : c.Valid m) (hm : 0 < M) (hh' : c.level m < M)
    (hx : c.LegAt M m w x) (lower : Bool) (p : Int × Int)
    (hb : VariableBox M v p)
    (hp : ∃ s ∈ segments (c.routeOn M m x lower), onBox s.1 s.2 p) : w = v := by
  have hh := valid_level_large hc
  have hband := legAt_band hm (by omega) hh' hx
  have he := routeOn_low_strip (by omega) lower p hb.2.2.1 hb.2.2.2 hp
  have hl := hb.1
  have hr := hb.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h <;> nlinarith

theorem same_page_starts_distinct {c d : Clause} {M m x y : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hm : 0 < M)
    (hcM : c.level m < M) (hdM : d.level m < M)
    (hx : c.Leg M m x) (hy : d.Leg M m y)
    (hne : c.index ≠ d.index) (hl : c.Laminar d) : x ≠ y := by
  intro he
  subst y
  have hc0 : 1 < c.level m := by have := valid_level_large hc; omega
  have hd0 : 1 < d.level m := by have := valid_level_large hd; omega
  obtain ⟨s,hs,hp⟩ := routeOn_start c M m x hc0 false
  obtain ⟨t,ht,hq⟩ := routeOn_start d M m x hd0 false
  exact intersection_none s t
    (pathCheck_axial (routeOn_check c M m x hc0 false) s hs)
    (pathCheck_axial (routeOn_check d M m x hd0 false) t ht)
    (same_page_separate hc hd hm hc0 hcM hd0 hdM hx hy hne hl false s hs t ht)
    _ ⟨hp,hq⟩

#print axioms valid_level_large
#print axioms legAt_band
#print axioms routeOn_boundary
#print axioms routeOn_low_strip
#print axioms route_meets_box_same_variable
#print axioms same_page_starts_distinct

end Clause

#print axioms variable_boxes_disjoint

end CPGBookCoordinates
