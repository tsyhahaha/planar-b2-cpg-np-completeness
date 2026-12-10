import CycleOuterUniqueness

/-! Exact first-horizontal, outer-vertical, and empty-page-closing pieces of
the actual incidence paths. This decomposition preserves all boundary points. -/

set_option autoImplicit false

namespace CPGVariableCycleRouting.Layout
open CPGCoordinateCertificate CPGVariableCyclePaths

variable {no nv : Nat}

def turnX (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) : Int :=
  if L.lower o ≠ L.lower (L.next o) then L.outer M o false
  else if L.increasing o then L.x o+L.x (L.next o) else L.outer M o incoming

def HorizontalPart (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) : Prop :=
  q.2 = L.y (L.chosen o incoming) ∧
    min (2*L.x (L.chosen o incoming)) (L.turnX M o incoming) ≤ q.1 ∧
    q.1 ≤ max (2*L.x (L.chosen o incoming)) (L.turnX M o incoming)

def VerticalPart (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) : Prop :=
  (L.CrossStep o ∧ q.1 = L.outer M o false ∧
    min (L.y (L.chosen o incoming)) 0 ≤ q.2 ∧ q.2 ≤ max (L.y (L.chosen o incoming)) 0) ∨
  (L.WrapStep o ∧ q.1 = L.outer M o incoming ∧
    min (L.y (L.chosen o incoming)) (-2*L.y (L.chosen o incoming)) ≤ q.2 ∧
    q.2 ≤ max (L.y (L.chosen o incoming)) (-2*L.y (L.chosen o incoming)))

def ClosingPart (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) : Prop :=
  L.WrapStep o ∧ q.2 = -2*L.y (L.chosen o incoming) ∧
    min (L.outer M o incoming) (L.center M o) ≤ q.1 ∧
    q.1 ≤ max (L.outer M o incoming) (L.center M o)

theorem trace_parts (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) : Trace (L.route M o incoming) q ↔
    L.HorizontalPart M o incoming q ∨ L.VerticalPart M o incoming q ∨
      L.ClosingPart M o incoming q := by
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · simp [route,HorizontalPart,VerticalPart,ClosingPart,CrossStep,WrapStep,turnX,hp,elbow_trace]
  · have hpage := of_not_not hp
    by_cases hi : L.increasing o
    · simp [route,HorizontalPart,VerticalPart,ClosingPart,CrossStep,WrapStep,turnX,hp,hi,hpage,straight_trace]
    · simp [route,HorizontalPart,VerticalPart,ClosingPart,CrossStep,WrapStep,turnX,hp,hi,hpage,around_trace]

theorem horizontal_trace (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) (hq : L.HorizontalPart M o incoming q) : Trace (L.route M o incoming) q :=
  (L.trace_parts M o incoming q).mpr (Or.inl hq)

theorem first_turn (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    (L.route M o incoming).getD 1 (0,0) = (L.turnX M o incoming,L.y (L.chosen o incoming)) := by
  unfold route turnX
  dsimp only
  split_ifs <;> rfl

theorem turn_direction (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o : Fin no) (incoming : Bool) :
    if L.lower (L.chosen o incoming) == incoming then
      2*L.x (L.chosen o incoming) < L.turnX M o incoming
    else L.turnX M o incoming < 2*L.x (L.chosen o incoming) := by
  have h := (L.route_departure hm hb hd o incoming).2
  simpa only [L.first_turn,Prod.fst] using h

theorem straight_turn (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (h : L.StraightStep o) : L.turnX M o incoming = L.x o+L.x (L.next o) := by
  simp [turnX,h.1,h.2]

theorem external_turn (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (h : ¬ L.StraightStep o) : L.turnX M o incoming = L.verticalX M o incoming := by
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · simp [turnX,verticalX,hp]
  · have hi : ¬ L.increasing o := fun hi => h ⟨of_not_not hp,hi⟩
    simp [turnX,verticalX,hp,hi]

theorem external_kind (L : Layout no nv) (o : Fin no) (h : ¬ L.StraightStep o) :
    L.CrossStep o ∨ L.WrapStep o := by
  by_cases hp : L.lower o ≠ L.lower (L.next o)
  · exact Or.inl hp
  · exact Or.inr ⟨of_not_not hp,fun hi => h ⟨of_not_not hp,hi⟩⟩

theorem vertical_kind (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) (hq : L.VerticalPart M o incoming q) : L.CrossStep o ∨ L.WrapStep o := by
  rcases hq with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem vertical_axis (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool)
    (q : Int × Int) (hq : L.VerticalPart M o incoming q) : q.1 = L.verticalX M o incoming := by
  rcases hq with h|h
  · have hp : L.lower o ≠ L.lower (L.next o) := h.1
    simpa [verticalX,hp] using h.2.1
  · simpa [verticalX,h.1.1] using h.2.1

theorem vertical_outer (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    L.verticalX M o incoming = L.center M o+8*M ∨
      L.verticalX M o incoming = L.center M o-8*M := by
  unfold verticalX
  split_ifs
  · exact L.outer_bounds M o false
  · exact L.outer_bounds M o incoming

#print axioms trace_parts
#print axioms turn_direction
#print axioms external_turn
#print axioms vertical_axis

end CPGVariableCycleRouting.Layout
