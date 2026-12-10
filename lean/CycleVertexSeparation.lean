import CycleRouteSeparation

/-! Distinct copy and implication vertices in the actual variable-box
layout. Endpoint presence is proved for every incidence, including loops. -/

set_option autoImplicit false

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths CPGSegmentDirections CPGGeometricOccurrenceOrder

variable {no nv : Nat}

theorem copy_on_own_route (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    Trace (L.route M o incoming) (L.copyPoint (L.chosen o incoming)) := by
  apply L.horizontal_trace
  simp [HorizontalPart,copyPoint]

theorem center_on_own_route (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    Trace (L.route M o incoming) (L.clausePoint M o) := by
  apply (L.trace_parts M o incoming _).mpr
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · right; left; left
    simp [CrossStep,clausePoint,hp]
  · have hpage := of_not_not hp
    have hy : L.y (L.chosen o incoming) = L.y o := by
      simp only [y,L.chosen_page o incoming hpage]
    by_cases hi : L.increasing o
    · left
      simp [HorizontalPart,clausePoint,turnX,hp,hi,hy]
    · right; right
      simp [ClosingPart,WrapStep,clausePoint,hp,hpage,hi,hy]

theorem copy_in_box (L : Layout no nv) {M : Int} (hm : 0 < M) (hb : L.Bounded M)
    (o : Fin no) : CPGBookCoordinates.VariableBox M (L.var o).val (L.copyPoint o) := by
  have h := L.route_in_box hm hb o false _ (L.copy_on_own_route M o false)
  exact h

theorem copy_injective (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) : Function.Injective L.copyPoint := by
  intro a b he
  have hv : L.var a = L.var b := by
    by_contra hne
    have hn : ((L.var a).val : Int) ≠ (L.var b).val := by
      intro he
      exact hne (Fin.ext (by omega))
    have ha := L.copy_in_box hm hb a
    have hb' := L.copy_in_box hm hb b
    rw [← he] at hb'
    exact CPGBookCoordinates.variable_boxes_disjoint hm hn _ ⟨ha,hb'⟩
  have hy : L.y a = L.y b := congrArg Prod.snd he
  have hx : 2*L.x a = 2*L.x b := congrArg Prod.fst he
  exact hd a b hv (L.y_eq_page a b hy) (by omega)

theorem clause_ne_copy (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no) :
    L.clausePoint M o ≠ L.copyPoint r := by
  intro he
  have hc := L.route_in_box hm hb o false _ (L.center_on_own_route M o false)
  have hr := L.copy_in_box hm hb r
  rw [he] at hc
  have hv : L.var r = L.var o := by
    by_contra hne
    have hn : ((L.var r).val : Int) ≠ (L.var o).val := by
      intro h
      exact hne (Fin.ext (by omega))
    exact CPGBookCoordinates.variable_boxes_disjoint hm hn _ ⟨hr,hc⟩
  have hfalse := L.copy_on_route hm hb hd o r false hv
    (he ▸ L.center_on_own_route M o false)
  have htrue := L.copy_on_route hm hb hd o r true hv
    (he ▸ L.center_on_own_route M o true)
  change r = o at hfalse
  rw [hfalse] at htrue he
  have hf : L.next o = o := htrue.symm
  have hi : ¬ L.increasing o := by
    change ¬ key L.lower L.x o < key L.lower L.x (L.next o)
    rw [hf]
    exact lt_irrefl _
  have hy := congrArg Prod.snd he
  cases hp : L.lower o <;> simp [clausePoint,hf,hi,copyPoint,y,hp] at hy

theorem clause_injective (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) : Function.Injective (L.clausePoint M) := by
  intro o r he
  by_contra hne
  have hpair : (o,false) ≠ (r,false) := fun h => hne (congrArg Prod.fst h)
  have h := L.route_pair hm hb hd o r false false hpair (L.clausePoint M o)
    (L.center_on_own_route M o false) (he.symm ▸ L.center_on_own_route M r false)
  rcases h with h|h
  · exact L.clause_ne_copy hm hb hd o (L.chosen o false) h.2
  · exact hne h.1

#print axioms copy_on_own_route
#print axioms center_on_own_route
#print axioms copy_injective
#print axioms clause_ne_copy
#print axioms clause_injective

end CPGVariableCycleRouting.Layout
