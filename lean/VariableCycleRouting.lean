import GeometricOccurrenceOrder
import BookVariableBoxes
import VariableCyclePaths

/-! The actual variable-cycle incidence path constructor, including a
singleton self-implication. This file proves local path validity and box
containment; pairwise routing separation is a further obligation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGVariableCycleRouting
open CPGCoordinateCertificate CPGVariableCyclePaths

variable {no nv : Nat}

structure Layout (no nv : Nat) where
  var : Fin no → Fin nv
  lower : Fin no → Bool
  x : Fin no → Int

namespace Layout

def next (L : Layout no nv) : Equiv.Perm (Fin no) :=
  CPGGeometricOccurrenceOrder.next L.var L.lower L.x

def center (L : Layout no nv) (M : Int) (o : Fin no) : Int := 20*M*(L.var o).val
def y (L : Layout no nv) (o : Fin no) : Int := if L.lower o then -2 else 2
def copyPoint (L : Layout no nv) (o : Fin no) : Int × Int := (2*L.x o,L.y o)
def chosen (L : Layout no nv) (o : Fin no) (incoming : Bool) : Fin no :=
  if incoming then L.next o else o
def increasing (L : Layout no nv) (o : Fin no) : Prop :=
  CPGGeometricOccurrenceOrder.key L.lower L.x o <
    CPGGeometricOccurrenceOrder.key L.lower L.x (L.next o)
instance (L : Layout no nv) (o : Fin no) : Decidable (L.increasing o) := inferInstanceAs
  (Decidable (CPGGeometricOccurrenceOrder.key L.lower L.x o <
    CPGGeometricOccurrenceOrder.key L.lower L.x (L.next o)))

def outer (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) : Int :=
  L.center M o + if L.lower o == incoming then 8*M else -8*M

def route (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) : Path :=
  let p := L.chosen o incoming
  if L.lower o ≠ L.lower (L.next o) then
    elbow (2*L.x p) (L.outer M o false) (L.y p) 0
  else if L.increasing o then
    straight (2*L.x p) (L.x o+L.x (L.next o)) (L.y p)
  else
    around (2*L.x p) (L.outer M o incoming) (L.center M o) (L.y p) (-2*L.y p)

def Bounded (L : Layout no nv) (M : Int) : Prop :=
  ∀ o, 10*M*(L.var o).val-3*M < L.x o ∧ L.x o < 10*M*(L.var o).val+3*M

def Distinct (L : Layout no nv) : Prop :=
  ∀ a b, L.var a = L.var b → L.lower a = L.lower b → L.x a = L.x b → a = b

theorem next_var (L : Layout no nv) (o : Fin no) : L.var (L.next o) = L.var o :=
  CPGGeometricOccurrenceOrder.next_same_variable L.var L.lower L.x o

theorem chosen_var (L : Layout no nv) (o : Fin no) (incoming : Bool) :
    L.var (L.chosen o incoming) = L.var o := by
  cases incoming
  · rfl
  · exact L.next_var o

theorem chosen_band (L : Layout no nv) {M : Int} (hb : L.Bounded M)
    (o : Fin no) (incoming : Bool) :
    L.center M o-6*M < 2*L.x (L.chosen o incoming) ∧
      2*L.x (L.chosen o incoming) < L.center M o+6*M := by
  have h := hb (L.chosen o incoming)
  rw [L.chosen_var] at h
  unfold center
  constructor <;> nlinarith

theorem outer_bounds (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) :
    L.outer M o incoming = L.center M o+8*M ∨
      L.outer M o incoming = L.center M o-8*M := by
  unfold outer
  split_ifs <;> omega

theorem chosen_ne_outer (L : Layout no nv) {M : Int} (hm : 0 < M) (hb : L.Bounded M)
    (o : Fin no) (incoming corner : Bool) :
    2*L.x (L.chosen o incoming) ≠ L.outer M o corner := by
  have h := L.chosen_band hb o incoming
  rcases L.outer_bounds M o corner with h'|h' <;> omega

theorem outer_ne_center (L : Layout no nv) {M : Int} (hm : 0 < M)
    (o : Fin no) (incoming : Bool) : L.outer M o incoming ≠ L.center M o := by
  rcases L.outer_bounds M o incoming with h|h <;> omega

theorem adjacent_x_ne (L : Layout no nv) (hd : L.Distinct) (o : Fin no)
    (hpage : L.lower o = L.lower (L.next o)) (hi : L.increasing o) :
    L.x o ≠ L.x (L.next o) := by
  intro hx
  have he := hd o (L.next o) (L.next_var o).symm hpage hx
  exact (ne_of_lt hi) (congrArg (CPGGeometricOccurrenceOrder.key L.lower L.x) he)

theorem route_check (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o : Fin no) (incoming : Bool) :
    pathCheck (L.route M o incoming) = true := by
  unfold route
  dsimp only
  split_ifs with hp hi
  · apply elbow_check (L.chosen_ne_outer hm hb o incoming false)
    unfold y
    split_ifs <;> omega
  · have hpage := of_not_not hp
    have hx := L.adjacent_x_ne hd o hpage hi
    apply straight_check
    cases incoming <;> simp only [chosen,Bool.false_eq_true,if_false,if_true] <;> omega
  · apply around_check (L.chosen_ne_outer hm hb o incoming incoming)
      (L.outer_ne_center hm o incoming)
    unfold y
    split_ifs <;> omega

theorem y_bounds (L : Layout no nv) (o : Fin no) : -2 ≤ L.y o ∧ L.y o ≤ 2 := by
  unfold y
  split_ifs <;> omega

theorem route_in_box (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (o : Fin no) (incoming : Bool) (q : Int × Int)
    (hq : Trace (L.route M o incoming) q) :
    CPGBookCoordinates.VariableBox M (L.var o).val q := by
  have hp := L.chosen_band hb o incoming
  have ha := L.chosen_band hb o false
  have hbn := L.chosen_band hb o true
  simp only [chosen,Bool.false_eq_true,if_false,if_true] at ha hbn
  have hy := L.y_bounds (L.chosen o incoming)
  have ho := L.outer_bounds M o incoming
  have ho' := L.outer_bounds M o false
  change L.center M o-8*M ≤ q.1 ∧ q.1 ≤ L.center M o+8*M ∧ -4 ≤ q.2 ∧ q.2 ≤ 4
  unfold route at hq
  dsimp only at hq
  split_ifs at hq with hpage hi
  · rcases (elbow_trace _ _ _ _ q).mp hq with hq|hq
    all_goals rcases ho' with ho'|ho' <;> omega
  · have hc : L.center M o-6*M < L.x o+L.x (L.next o) ∧
        L.x o+L.x (L.next o) < L.center M o+6*M := by omega
    have hq' := (straight_trace _ _ _ q).mp hq
    omega
  · rcases (around_trace _ _ _ _ _ q).mp hq with hq|hq|hq
    all_goals rcases ho with ho|ho <;> omega

theorem different_variables_separate (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hb : L.Bounded M) (hd : L.Distinct) (o r : Fin no)
    (hne : L.var o ≠ L.var r) (incoming other : Bool) :
    ∀ s ∈ segments (L.route M o incoming), ∀ t ∈ segments (L.route M r other),
      intersection s t = .none := by
  intro s hs t ht
  apply intersection_of_disjoint s t
    (pathCheck_axial (L.route_check hm hb hd o incoming) s hs)
    (pathCheck_axial (L.route_check hm hb hd r other) t ht)
  rintro q ⟨hq,hq'⟩
  have hv : (L.var o).val ≠ (L.var r).val := fun he => hne (Fin.ext he)
  have hv' : ((L.var o).val : Int) ≠ (L.var r).val := by omega
  exact CPGBookCoordinates.variable_boxes_disjoint hm hv' q
    ⟨L.route_in_box hm hb o incoming q ⟨s,hs,hq⟩,
      L.route_in_box hm hb r other q ⟨t,ht,hq'⟩⟩

theorem original_collision_local (L : Layout no nv) {M m : Int}
    (hm : 0 < M) (hb : L.Bounded M) (o r : Fin no) (incoming : Bool)
    (c : CPGBookCoordinates.Clause) (hc : c.Valid m) (hh : c.level m < M)
    (hx : c.LegAt M m (L.var r).val (L.x r)) (q : Int × Int)
    (hcycle : Trace (L.route M o incoming) q)
    (horiginal : Trace (c.routeOn M m (L.x r) (L.lower r)) q) :
    L.var r = L.var o ∧ q.1 = 2*L.x r ∧
      (if L.lower r then q.2 ≤ -2 else 2 ≤ q.2) := by
  have box := L.route_in_box hm hb o incoming q hcycle
  have level := CPGBookCoordinates.Clause.valid_level_large hc
  have hv := CPGBookCoordinates.Clause.route_meets_box_same_variable hc hm hh hx
    (L.lower r) q box horiginal
  refine ⟨Fin.ext (by omega),?_,?_⟩
  · exact CPGBookCoordinates.Clause.routeOn_low_strip (by omega) (L.lower r) q
      box.2.2.1 box.2.2.2 horiginal
  · exact CPGBookCoordinates.Clause.routeOn_height (by omega) (L.lower r) q horiginal

#print axioms route_check
#print axioms route_in_box
#print axioms different_variables_separate
#print axioms original_collision_local

end Layout
end CPGVariableCycleRouting
