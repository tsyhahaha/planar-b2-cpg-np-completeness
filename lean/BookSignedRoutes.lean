import BookIncidenceRoutes
import CoordinateReflection

/-! The actual clause routes on both pages. Same-page separation is inherited
from the explicit laminar bars; opposite pages lie in y >= 2 and y <= -2. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookCoordinates.Clause
open CPGCoordinateCertificate CPGSegmentDirections

def pagePoint (lower : Bool) (p : Int × Int) : Int × Int :=
  if lower then HorizontalReflection.point p else p

def sheetPath (lower : Bool) (p : Path) : Path :=
  if lower then HorizontalReflection.path p else p

def routeOn (c : Clause) (M m x : Int) (lower : Bool) : Path :=
  sheetPath lower (c.route M m x)

theorem pagePoint_twice (lower : Bool) (p : Int × Int) :
    pagePoint lower (pagePoint lower p) = p := by
  cases lower <;> simp [pagePoint,HorizontalReflection.point]

theorem pagePoint_injective (lower : Bool) : Function.Injective (pagePoint lower) :=
  Function.Involutive.injective (pagePoint_twice lower)

theorem sheetPath_trace (lower : Bool) (p : Path) (q : Int × Int) :
    (∃ s ∈ segments (sheetPath lower p), onBox s.1 s.2 q) ↔
    ∃ s ∈ segments p, onBox s.1 s.2 (pagePoint lower q) := by
  cases lower
  · rfl
  · exact HorizontalReflection.trace_map p q

theorem routeOn_check (c : Clause) (M m x : Int) (hh : 1 < c.level m) (lower : Bool) :
    pathCheck (c.routeOn M m x lower) = true := by
  cases lower
  · exact route_check c M m x hh
  · exact HorizontalReflection.pathCheck_map _ (route_check c M m x hh)

theorem routeOn_height {c : Clause} {M m x : Int} (hh : 1 < c.level m)
    (lower : Bool) (p : Int × Int)
    (hp : ∃ s ∈ segments (c.routeOn M m x lower), onBox s.1 s.2 p) :
    if lower then p.2 ≤ -2 else 2 ≤ p.2 := by
  have h := (route_trace c M m x hh (pagePoint lower p)).mp
    ((sheetPath_trace lower (c.route M m x) p).mp hp)
  cases lower <;> simp only [pagePoint,Bool.false_eq_true,if_false,if_true,
    HorizontalReflection.point] at h ⊢ <;> rcases h with h|h <;> omega

theorem same_page_separate {c d : Clause} {M m x y : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hm : 0 < M)
    (hc0 : 1 < c.level m) (hcM : c.level m < M)
    (hd0 : 1 < d.level m) (hdM : d.level m < M)
    (hx : c.Leg M m x) (hy : d.Leg M m y)
    (hne : c.index ≠ d.index) (hl : c.Laminar d) (lower : Bool) :
    ∀ s ∈ segments (c.routeOn M m x lower), ∀ t ∈ segments (d.routeOn M m y lower),
      intersection s t = .none := by
  intro s hs t ht
  apply intersection_of_disjoint s t
    (pathCheck_axial (routeOn_check c M m x hc0 lower) s hs)
    (pathCheck_axial (routeOn_check d M m y hd0 lower) t ht)
  rintro p ⟨hp,hq⟩
  obtain ⟨s',hs',hp'⟩ := (sheetPath_trace lower (c.route M m x) p).mp ⟨s,hs,hp⟩
  obtain ⟨t',ht',hq'⟩ := (sheetPath_trace lower (d.route M m y) p).mp ⟨t,ht,hq⟩
  exact intersection_none s' t'
    (pathCheck_axial (route_check c M m x hc0) s' hs')
    (pathCheck_axial (route_check d M m y hd0) t' ht')
    (different_clauses_separate hc hd hm hc0 hcM hd0 hdM hx hy hne hl s' hs' t' ht')
    (pagePoint lower p) ⟨hp',hq'⟩

theorem opposite_pages_separate (c d : Clause) (M m x y : Int)
    (hc : 1 < c.level m) (hd : 1 < d.level m)
    (lower other : Bool) (hne : lower ≠ other) :
    ∀ s ∈ segments (c.routeOn M m x lower), ∀ t ∈ segments (d.routeOn M m y other),
      intersection s t = .none := by
  intro s hs t ht
  apply intersection_of_disjoint s t
    (pathCheck_axial (routeOn_check c M m x hc lower) s hs)
    (pathCheck_axial (routeOn_check d M m y hd other) t ht)
  rintro p ⟨hp,hq⟩
  have hc' := routeOn_height hc lower p ⟨s,hs,hp⟩
  have hd' := routeOn_height hd other p ⟨t,ht,hq⟩
  cases lower <;> cases other <;> simp_all <;> omega

theorem same_page_single {c : Clause} {M m x y : Int}
    (hc : c.Valid m) (hm : 0 < M) (hh : 1 < c.level m) (hh' : c.level m < M)
    (hx : c.Leg M m x) (hy : c.Leg M m y) (hne : x ≠ y)
    (lower : Bool) (p : Int × Int)
    (hp : ∃ s ∈ segments (c.routeOn M m x lower), onBox s.1 s.2 p)
    (hq : ∃ s ∈ segments (c.routeOn M m y lower), onBox s.1 s.2 p) :
    p = pagePoint lower (c.center2 M m,2*c.level m) := by
  have same := same_clause_single hc hm hh hh' hx hy hne (pagePoint lower p)
    ((sheetPath_trace lower (c.route M m x) p).mp hp)
    ((sheetPath_trace lower (c.route M m y) p).mp hq)
  exact pagePoint_injective lower (same.trans (pagePoint_twice lower _).symm)

theorem center_on_page_route (c : Clause) (M m x : Int)
    (hh : 1 < c.level m) (lower : Bool) :
    ∃ s ∈ segments (c.routeOn M m x lower),
      onBox s.1 s.2 (pagePoint lower (c.center2 M m,2*c.level m)) := by
  apply (sheetPath_trace lower (c.route M m x) _).mpr
  rw [pagePoint_twice]
  exact center_on_route c M m x hh

#print axioms routeOn_check
#print axioms same_page_separate
#print axioms opposite_pages_separate
#print axioms same_page_single

end CPGBookCoordinates.Clause
