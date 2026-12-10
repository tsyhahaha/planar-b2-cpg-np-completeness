import BookOccurrenceLayout

/-! Original-clause incidences with actual occurrence identifiers and clause
centers. All intersections are inherited from the checked book coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookOccurrenceLayout.Input
open CPGBookCoordinates CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths

variable {nv nc no : Nat}

def originalPoint (S : Input nv nc no) (M : Int) (c : Fin nc) : Int × Int :=
  Clause.pagePoint (S.lower c) ((S.clause c).center2 M nc,2*(S.clause c).level nc)

def originalRoute (S : Input nv nc no) (M : Int) (o : Fin no) : Path :=
  (S.clause (S.sat.source.clause o)).routeOn M nc ((S.layout M).x o) (S.lower (S.sat.source.clause o))

theorem original_check (S : Input nv nc no) (M : Int) (o : Fin no) :
    pathCheck (S.originalRoute M o) = true := by
  have h := Clause.valid_level_large (S.valid (S.sat.source.clause o))
  exact Clause.routeOn_check _ _ _ _ (by omega) _

theorem original_center_on_route (S : Input nv nc no) (M : Int) (o : Fin no) :
    Trace (S.originalRoute M o) (S.originalPoint M (S.sat.source.clause o)) := by
  have h := Clause.valid_level_large (S.valid (S.sat.source.clause o))
  exact Clause.center_on_page_route _ _ _ _ (by omega) _

theorem same_clause_x_injective (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a b : Fin no)
    (hc : S.sat.source.clause a = S.sat.source.clause b)
    (hx : (S.layout M).x a = (S.layout M).x b) : a = b := by
  have hslot : S.sat.slot a = S.sat.slot b := by
    apply Clause.slotX_injective (S.valid (S.sat.source.clause a)) hm (hlevels _)
      (S.sat.slot a) (S.sat.slot b) (S.slot_valid a)
    · simpa only [hc] using S.slot_valid b
    · change (S.clause (S.sat.source.clause a)).slotX M nc (S.sat.slot a) =
        (S.clause (S.sat.source.clause b)).slotX M nc (S.sat.slot b) at hx
      simpa only [hc] using hx
  exact S.sat.slots_injective (Prod.ext hc hslot)

theorem original_different_clauses (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a b : Fin no)
    (hc : S.sat.source.clause a ≠ S.sat.source.clause b) :
    ∀ s ∈ segments (S.originalRoute M a), ∀ t ∈ segments (S.originalRoute M b),
      intersection s t = .none := by
  have ha0 : 1 < (S.clause (S.sat.source.clause a)).level nc := by
    have := Clause.valid_level_large (S.valid (S.sat.source.clause a)); omega
  have hb0 : 1 < (S.clause (S.sat.source.clause b)).level nc := by
    have := Clause.valid_level_large (S.valid (S.sat.source.clause b)); omega
  by_cases hp : S.lower (S.sat.source.clause a) = S.lower (S.sat.source.clause b)
  · have hi : (S.clause (S.sat.source.clause a)).index ≠ (S.clause (S.sat.source.clause b)).index := by
      rw [S.index,S.index]
      intro h
      exact hc (Fin.ext (by omega))
    have h := Clause.same_page_separate (S.valid _) (S.valid _) hm ha0 (hlevels _) hb0 (hlevels _)
      (Clause.legAt_leg (S.layout_legAt M a)) (Clause.legAt_leg (S.layout_legAt M b))
      hi (S.laminar _ _ hc hp) (S.lower (S.sat.source.clause a))
    simpa only [originalRoute,hp] using h
  · exact Clause.opposite_pages_separate _ _ _ _ _ _ ha0 hb0 _ _ hp

theorem original_pair (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a b : Fin no) (hne : a ≠ b)
    (q : Int × Int) (ha : Trace (S.originalRoute M a) q) (hb : Trace (S.originalRoute M b) q) :
    S.sat.source.clause a = S.sat.source.clause b ∧ q = S.originalPoint M (S.sat.source.clause a) := by
  by_cases hc : S.sat.source.clause a = S.sat.source.clause b
  · have ha0 : 1 < (S.clause (S.sat.source.clause a)).level nc := by
      have := Clause.valid_level_large (S.valid (S.sat.source.clause a)); omega
    have hx : (S.layout M).x a ≠ (S.layout M).x b :=
      fun h => hne (S.same_clause_x_injective hm hlevels a b hc h)
    have hbLeg : (S.clause (S.sat.source.clause a)).Leg M nc ((S.layout M).x b) := by
      simpa only [hc] using Clause.legAt_leg (S.layout_legAt M b)
    have hb' : Trace ((S.clause (S.sat.source.clause a)).routeOn M nc ((S.layout M).x b)
        (S.lower (S.sat.source.clause a))) q := by simpa only [originalRoute,hc] using hb
    refine ⟨hc,?_⟩
    exact Clause.same_page_single (S.valid _) hm ha0 (hlevels _)
      (Clause.legAt_leg (S.layout_legAt M a)) hbLeg hx _ q ha hb'
  · obtain ⟨s,hs,hq⟩ := ha
    obtain ⟨t,ht,hq'⟩ := hb
    exact False.elim (intersection_none s t
      (pathCheck_axial (S.original_check M a) s hs) (pathCheck_axial (S.original_check M b) t ht)
      (S.original_different_clauses hm hlevels a b hc s hs t ht) q ⟨hq,hq'⟩)

theorem original_no_overlap (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a b : Fin no) (hne : a ≠ b)
    (s : Segment) (hs : s ∈ segments (S.originalRoute M a))
    (t : Segment) (ht : t ∈ segments (S.originalRoute M b)) : intersection s t ≠ .overlap := by
  intro hit
  obtain ⟨p,d,h1,h2⟩ := overlap_common_direction s t
    (pathCheck_axial (S.original_check M a) s hs) (pathCheck_axial (S.original_check M b) t ht) hit
  have h1' := (Finset.mem_filter.mp h1).2
  have h2' := (Finset.mem_filter.mp h2).2
  have hp := (S.original_pair hm hlevels a b hne p ⟨s,hs,h1'.1⟩ ⟨t,ht,h2'.1⟩).2
  have hp' := (S.original_pair hm hlevels a b hne (step p d) ⟨s,hs,h1'.2⟩ ⟨t,ht,h2'.2⟩).2
  exact step_ne p d (hp'.trans hp.symm)

#print axioms original_check
#print axioms original_center_on_route
#print axioms original_pair
#print axioms original_no_overlap

end CPGBookOccurrenceLayout.Input
