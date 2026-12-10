import SourceInitialState
import FiniteOwnedPatch

/-! A compatible, owned patch for each actual source node. Binary/ternary
clause orientations come from the same source rotation; the variable sign
selects the original positive or negative wheel ports. -/

set_option autoImplicit false

namespace CPGSourcePatchCertificates
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGPlanarMapTransfer CPGSourcePortFamily CPGMultiportOwnedState
open CPGCorePortPatches CPGFormulaClausePorts

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

noncomputable def positive (o : Fin (occurrenceCount f)) :
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc) (.inl o) := by
  apply Certificate.ofFinite (e := 17) (k := 11) (f := 7)
    (CPGSourcePatchLabels.owner F P) (.inl o) _
    VariablePositive.map VariablePositive.ports VariablePositive.edge_pairing
    VariablePositive.EN VariablePositive.node_orbit (CPGSourcePatchLabels.label F P (.inl o))
    (CPGSourcePatchLabels.label_injective F P (.inl o)) (CPGSourcePatchLabels.owner_label F P (.inl o))
  · intro x i
    exact reach_trans VariablePositive.map (VariablePositive.connected x)
      (reach_symm VariablePositive.map (VariablePositive.connected _))
  · exact VariablePositive.route
  · exact VariablePositive.budget

noncomputable def negative (o : Fin (occurrenceCount f)) :
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc) (.inl o) := by
  apply Certificate.ofFinite (e := 17) (k := 11) (f := 7)
    (CPGSourcePatchLabels.owner F P) (.inl o) _
    VariableNegative.map VariableNegative.ports VariableNegative.edge_pairing
    VariableNegative.EN VariableNegative.node_orbit (CPGSourcePatchLabels.label F P (.inl o))
    (CPGSourcePatchLabels.label_injective F P (.inl o)) (CPGSourcePatchLabels.owner_label F P (.inl o))
  · intro x i
    exact reach_trans VariableNegative.map (VariableNegative.connected x)
      (reach_symm VariableNegative.map (VariableNegative.connected _))
  · exact VariableNegative.route
  · exact VariableNegative.budget

noncomputable def implication (o : Fin (occurrenceCount f)) :
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc) (.inr (.inr o)) := by
  apply Certificate.ofFinite (e := 17) (k := 12) (f := 6)
    (CPGSourcePatchLabels.owner F P) (.inr (.inr o)) _
    ClauseTwo.map ClauseTwo.ports ClauseTwo.edge_pairing
    ClauseTwo.EN ClauseTwo.node_orbit (CPGSourcePatchLabels.label F P (.inr (.inr o)))
    (CPGSourcePatchLabels.label_injective F P (.inr (.inr o)))
    (CPGSourcePatchLabels.owner_label F P (.inr (.inr o)))
  · intro x i
    exact reach_trans ClauseTwo.map (ClauseTwo.connected x)
      (reach_symm ClauseTwo.map (ClauseTwo.connected _))
  · exact ClauseTwo.route
  · exact ClauseTwo.budget

def sizedLabel {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (x : Fin (10+r)) :
    (F.satInput.normalized P).Vertex :=
  CPGSourcePatchLabels.label F P (.inr (.inl j))
    ((finCongr (congrArg (fun n => 10+n) hr.symm)) x)

theorem sizedLabel_injective {r : Nat} (j : Fin f.length) (hr : f[j].length=r) :
    Function.Injective (sizedLabel F P j hr) :=
  (CPGSourcePatchLabels.label_injective F P (.inr (.inl j))).comp (finCongr _).injective

theorem sizedLabel_owner {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (x : Fin (10+r)) :
    CPGSourcePatchLabels.owner F P (sizedLabel F P j hr x)=Sum.inr (Sum.inl j) :=
  CPGSourcePatchLabels.owner_label F P _ _

noncomputable def binary (j : Fin f.length) (hr : f[j].length=2) :
    Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order := by
  apply Certificate.ofFinite (e := 17) (k := 12) (f := 6)
    (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j)) _
    ClauseTwo.map ClauseTwo.ports ClauseTwo.edge_pairing
    ClauseTwo.EN ClauseTwo.node_orbit (sizedLabel F P j hr)
    (sizedLabel_injective F P j hr) (sizedLabel_owner F P j hr)
  · intro x i
    exact reach_trans ClauseTwo.map (ClauseTwo.connected x)
      (reach_symm ClauseTwo.map (ClauseTwo.connected _))
  · rw [order_two F C hc j hr P]
    exact ClauseTwo.route
  · exact ClauseTwo.budget

noncomputable def ternary (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThree.order) :
    Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order := by
  apply Certificate.ofFinite (e := 18) (k := 13) (f := 6)
    (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j)) _
    ClauseThree.map ClauseThree.ports ClauseThree.edge_pairing
    ClauseThree.EN ClauseThree.node_orbit (sizedLabel F P j hr)
    (sizedLabel_injective F P j hr) (sizedLabel_owner F P j hr)
  · intro x i
    exact reach_trans ClauseThree.map (ClauseThree.connected x)
      (reach_symm ClauseThree.map (ClauseThree.connected _))
  · rw [ho]
    exact ClauseThree.route
  · exact ClauseThree.budget

noncomputable def ternaryReverse (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThreeReverse.order) :
    Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order := by
  apply Certificate.ofFinite (e := 18) (k := 13) (f := 6)
    (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j)) _
    ClauseThreeReverse.map ClauseThreeReverse.ports ClauseThreeReverse.edge_pairing
    ClauseThreeReverse.EN ClauseThreeReverse.node_orbit (sizedLabel F P j hr)
    (sizedLabel_injective F P j hr) (sizedLabel_owner F P j hr)
  · intro x i
    exact reach_trans ClauseThreeReverse.map (ClauseThreeReverse.connected x)
      (reach_symm ClauseThreeReverse.map (ClauseThreeReverse.connected _))
  · rw [ho]
    exact ClauseThreeReverse.route
  · exact ClauseThreeReverse.budget

noncomputable def ofSized {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (D : Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order) :
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc)
      (.inr (.inl j)) := by
  subst r
  exact D

noncomputable def original (j : Fin f.length) :
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc)
      (.inr (.inl j)) := by
  classical
  by_cases h2 : f[j].length=2
  · exact ofSized F P C hc j h2 (binary F P C hc j h2)
  · have h3 : f[j].length=3 := (F.clause_size j).resolve_left h2
    by_cases ho : (portsOfSize F C hc j h3 P).order=ClauseThree.order
    · exact ofSized F P C hc j h3 (ternary F P C hc j h3 ho)
    · exact ofSized F P C hc j h3
        (ternaryReverse F P C hc j h3 ((order_three F C hc j h3 P).resolve_left ho))

noncomputable def family : (v : Node f) →
    Patch (arity f) (CPGSourcePatchLabels.owner F P) (CPGSourceInitialState.order F P C hc) v
  | .inl o => if F.satInput.source.positive o then positive F P C hc o else negative F P C hc o
  | .inr (.inl j) => original F P C hc j
  | .inr (.inr o) => implication F P C hc o

#print axioms positive
#print axioms negative
#print axioms implication
#print axioms binary
#print axioms ternary
#print axioms ternaryReverse
#print axioms original
#print axioms family

end CPGSourcePatchCertificates
