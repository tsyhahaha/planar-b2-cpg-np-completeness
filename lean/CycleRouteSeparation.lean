import CycleHorizontalSeparation
import CycleOuterIntersections

/-! Complete pairwise intersection classification for all actual variable
cycle incidences, including both endpoints of a singleton self-implication. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths CPGSegmentDirections

variable {no nv : Nat}

def AllowedMeeting (L : Layout no nv) (M : Int) (o r : Fin no) (incoming other : Bool)
    (q : Int × Int) : Prop :=
  (L.chosen o incoming = L.chosen r other ∧ q = L.copyPoint (L.chosen o incoming)) ∨
    (o = r ∧ q = L.clausePoint M o)

theorem same_variable_pair (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : Trace (L.route M o incoming) q) (hr : Trace (L.route M r other) q) :
    L.AllowedMeeting M o r incoming other q := by
  have hne' : (r,other) ≠ (o,incoming) := Ne.symm hne
  rcases (L.trace_parts M o incoming q).mp hq with hq|hq|hq <;>
    rcases (L.trace_parts M r other q).mp hr with hr|hr|hr
  · exact L.horizontal_pair hm hb hd o r incoming other hv hne q hq hr
  · exact False.elim (L.horizontal_vertical_impossible hm hb hd o r incoming other hv hne q hq hr)
  · exact False.elim (L.horizontal_closing_impossible M o r incoming other q hq hr)
  · exact False.elim (L.horizontal_vertical_impossible hm hb hd r o other incoming hv.symm hne' q hr hq)
  · exact Or.inr (L.vertical_pair_center hm hd o r incoming other hv hne q hq hr)
  · exact False.elim (L.closing_vertical_impossible hm r o other incoming hv.symm hne' q hr hq)
  · exact False.elim (L.horizontal_closing_impossible M r o other incoming q hr hq)
  · exact False.elim (L.closing_vertical_impossible hm o r incoming other hv hne q hq hr)
  · exact Or.inr (L.closing_pair_center M o r incoming other hv hne q hq hr)

theorem route_pair (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hne : (o,incoming) ≠ (r,other)) (q : Int × Int)
    (hq : Trace (L.route M o incoming) q) (hr : Trace (L.route M r other) q) :
    L.AllowedMeeting M o r incoming other q := by
  by_cases hv : L.var o = L.var r
  · exact L.same_variable_pair hm hb hd o r incoming other hv hne q hq hr
  · obtain ⟨s,hs,hit⟩ := hq
    obtain ⟨t,ht,hit'⟩ := hr
    exact False.elim (intersection_none s t
      (pathCheck_axial (L.route_check hm hb hd o incoming) s hs)
      (pathCheck_axial (L.route_check hm hb hd r other) t ht)
      (L.different_variables_separate hm hb hd o r hv incoming other s hs t ht) q ⟨hit,hit'⟩)

theorem same_step_same_start_fixed (L : Layout no nv) (o : Fin no) (incoming other : Bool)
    (hne : incoming ≠ other) (he : L.chosen o incoming = L.chosen o other) : L.next o = o := by
  cases incoming <;> cases other
  · exact False.elim (hne rfl)
  · exact he.symm
  · exact he
  · exact False.elim (hne rfl)

theorem fixed_ends_not_adjacent (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (hf : L.next o = o) (d : Fin 4) :
    step (L.copyPoint (L.chosen o incoming)) d ≠ L.clausePoint M o ∧
      step (L.clausePoint M o) d ≠ L.copyPoint (L.chosen o incoming) := by
  have hc : L.chosen o incoming = o := by cases incoming <;> simp [chosen,hf]
  have hi : ¬ L.increasing o := by
    change ¬ CPGGeometricOccurrenceOrder.key L.lower L.x o <
      CPGGeometricOccurrenceOrder.key L.lower L.x (L.next o)
    rw [hf]
    exact lt_irrefl _
  have hclause : L.clausePoint M o = (L.center M o,-2*L.y o) := by simp [clausePoint,hf,hi]
  rw [hc,hclause]
  constructor <;> intro he
  all_goals have hy := congrArg Prod.snd he
  all_goals fin_cases d <;> cases hp : L.lower o <;> simp [step,copyPoint,y,hp] at hy

theorem route_no_overlap (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hne : (o,incoming) ≠ (r,other))
    (s : Segment) (hs : s ∈ segments (L.route M o incoming))
    (t : Segment) (ht : t ∈ segments (L.route M r other)) : intersection s t ≠ .overlap := by
  intro hover
  obtain ⟨p,d,hd1,hd2⟩ := overlap_common_direction s t
    (pathCheck_axial (L.route_check hm hb hd o incoming) s hs)
    (pathCheck_axial (L.route_check hm hb hd r other) t ht) hover
  have h1 := (Finset.mem_filter.mp hd1).2
  have h2 := (Finset.mem_filter.mp hd2).2
  have hp := L.route_pair hm hb hd o r incoming other hne p ⟨s,hs,h1.1⟩ ⟨t,ht,h2.1⟩
  have hp' := L.route_pair hm hb hd o r incoming other hne (step p d) ⟨s,hs,h1.2⟩ ⟨t,ht,h2.2⟩
  rcases hp with hp|hp <;> rcases hp' with hp'|hp'
  · exact step_ne p d (hp'.2.trans hp.2.symm)
  · have he := hp'.1
    subst r
    have hf := L.same_step_same_start_fixed o incoming other
      (fun he => hne (Prod.ext rfl he)) hp.1
    exact (L.fixed_ends_not_adjacent M o incoming hf d).1
      ((congrArg (fun q => step q d) hp.2).symm.trans hp'.2)
  · have he := hp.1
    subst r
    have hf := L.same_step_same_start_fixed o incoming other
      (fun he => hne (Prod.ext rfl he)) hp'.1
    exact (L.fixed_ends_not_adjacent M o incoming hf d).2
      ((congrArg (fun q => step q d) hp.2).symm.trans hp'.2)
  · exact step_ne p d (hp'.2.trans hp.2.symm)

theorem route_segment_intersections (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hne : (o,incoming) ≠ (r,other))
    (s : Segment) (hs : s ∈ segments (L.route M o incoming))
    (t : Segment) (ht : t ∈ segments (L.route M r other)) :
    intersection s t = .none ∨ ∃ q, intersection s t = .point q ∧
      L.AllowedMeeting M o r incoming other q := by
  cases hit : intersection s t with
  | none => exact Or.inl rfl
  | point q =>
    have on := (intersection_point_iff s t
      (pathCheck_axial (L.route_check hm hb hd o incoming) s hs)
      (pathCheck_axial (L.route_check hm hb hd r other) t ht) q hit q).mpr rfl
    exact Or.inr ⟨q,rfl,L.route_pair hm hb hd o r incoming other hne q ⟨s,hs,on.1⟩ ⟨t,ht,on.2⟩⟩
  | overlap => exact False.elim (L.route_no_overlap hm hb hd o r incoming other hne s hs t ht hit)

#print axioms route_pair
#print axioms fixed_ends_not_adjacent
#print axioms route_no_overlap
#print axioms route_segment_intersections

end CPGVariableCycleRouting.Layout
