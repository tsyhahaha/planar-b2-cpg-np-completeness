import CycleRouteEndpoints

/-! Uniqueness of the outer channels used by a variable's implication cycle.
The proof uses the actual sorted permutation and coordinate injectivity. -/

set_option autoImplicit false

namespace CPGVariableCycleRouting.Layout
open CPGGeometricOccurrenceOrder

variable {no nv : Nat}

def StraightStep (L : Layout no nv) (o : Fin no) : Prop :=
  L.lower o = L.lower (L.next o) ∧ L.increasing o
def CrossStep (L : Layout no nv) (o : Fin no) : Prop :=
  L.lower o ≠ L.lower (L.next o)
def WrapStep (L : Layout no nv) (o : Fin no) : Prop :=
  L.lower o = L.lower (L.next o) ∧ ¬ L.increasing o

theorem center_eq (L : Layout no nv) (M : Int) (o r : Fin no)
    (hv : L.var o = L.var r) : L.center M o = L.center M r := by simp only [center,hv]

theorem wrap_unique (L : Layout no nv) (o r : Fin no) (hv : L.var o = L.var r)
    (ho : ¬ L.increasing o) (hr : ¬ L.increasing r) : o = r := by
  have bound (a b : Fin no) (he : L.var b = L.var a) (hn : ¬ L.increasing a) :
      key L.lower L.x b ≤ key L.lower L.x a := by
    rcases next_step L.var L.lower L.x a with h|h
    · exact False.elim (hn h.1)
    · exact (h b he).2
  exact key_injective L.lower L.x (le_antisymm (bound r o hv hr) (bound o r hv.symm ho))

theorem wrap_cross_impossible (L : Layout no nv) (o r : Fin no)
    (hv : L.var o = L.var r) (ho : L.WrapStep o) (hr : L.CrossStep r) : False := by
  have h1 := wrap_one_page L.var L.lower L.x o ho.2 ho.1 r hv.symm
  have h2 := wrap_one_page L.var L.lower L.x o ho.2 ho.1 (L.next r)
    ((L.next_var r).trans hv.symm)
  exact hr (h1.trans h2.symm)

theorem cross_unique (L : Layout no nv) (hd : L.Distinct) (o r : Fin no)
    (hv : L.var o = L.var r) (ho : L.CrossStep o) (hr : L.CrossStep r)
    (hp : L.lower o = L.lower r) : o = r := by
  apply hd o r hv hp
  cases hpo : L.lower o
  · have hpr : L.lower r = false := hp.symm.trans hpo
    have hno : L.lower (L.next o) = true := by cases h : L.lower (L.next o) <;> simp_all [CrossStep]
    have hnr : L.lower (L.next r) = true := by cases h : L.lower (L.next r) <;> simp_all [CrossStep]
    have h1 := (right_transition L.var L.lower L.x o hpo hno r hv.symm).1 hpr
    have h2 := (right_transition L.var L.lower L.x r hpr hnr o hv).1 hpo
    omega
  · have hpr : L.lower r = true := hp.symm.trans hpo
    have hno : L.lower (L.next o) = false := by cases h : L.lower (L.next o) <;> simp_all [CrossStep]
    have hnr : L.lower (L.next r) = false := by cases h : L.lower (L.next r) <;> simp_all [CrossStep]
    have h1 := (left_transition L.var L.lower L.x o hpo hno r hv.symm).1 hpr
    have h2 := (left_transition L.var L.lower L.x r hpr hnr o hv).1 hpo
    omega

def verticalX (L : Layout no nv) (M : Int) (o : Fin no) (incoming : Bool) : Int :=
  if L.lower o ≠ L.lower (L.next o) then L.outer M o false else L.outer M o incoming

theorem vertical_channel_unique (L : Layout no nv) {M : Int} (hm : 0 < M)
    (hd : L.Distinct) (o r : Fin no) (incoming other : Bool)
    (hv : L.var o = L.var r) (ho : L.CrossStep o ∨ L.WrapStep o)
    (hr : L.CrossStep r ∨ L.WrapStep r)
    (he : L.verticalX M o incoming = L.verticalX M r other) : o = r := by
  rcases ho with ho|ho <;> rcases hr with hr|hr
  · apply L.cross_unique hd o r hv ho hr
    have hc := L.center_eq M o r hv
    change L.lower o ≠ L.lower (L.next o) at ho
    change L.lower r ≠ L.lower (L.next r) at hr
    simp only [verticalX,if_pos ho,if_pos hr] at he
    cases hpo : L.lower o <;> cases hpr : L.lower r
    · rfl
    · simp [outer,hpo,hpr] at he; omega
    · simp [outer,hpo,hpr] at he; omega
    · rfl
  · exact False.elim (L.wrap_cross_impossible r o hv.symm hr ho)
  · exact False.elim (L.wrap_cross_impossible o r hv ho hr)
  · exact L.wrap_unique o r hv ho.2 hr.2

#print axioms wrap_unique
#print axioms wrap_cross_impossible
#print axioms cross_unique
#print axioms vertical_channel_unique

end CPGVariableCycleRouting.Layout
