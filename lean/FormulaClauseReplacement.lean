import FormulaClausePortMatching
import CorePortReplacement

/-! Replace an actual original binary/ternary clause by the certified original
clause patch. The chosen orientation is proved equal to the induced source
order, and every actual slot is retained. -/

set_option autoImplicit false

namespace CPGFormulaClauseReplacement
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGPlanarMapTransfer CPGMultiportSplice CPGFormulaClausePorts CPGCorePortPatches
open CPGNormalizedIncidenceRotation CPGCorePortReplacement CPGMultiportFaces

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (j : Fin f.length)

noncomputable def binaryMap (hr : f[j].length=2) : Hypermap (occurrenceCount f*6+34) :=
  splice (expandedMap P C) ClauseTwo.map (portsOfSize F C hc j hr P)
    ClauseTwo.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseTwo.edge_pairing)

noncomputable def ternaryMap (hr : f[j].length=3) : Hypermap (occurrenceCount f*6+36) :=
  splice (expandedMap P C) ClauseThree.map (portsOfSize F C hc j hr P)
    ClauseThree.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseThree.edge_pairing)

noncomputable def ternaryReverseMap (hr : f[j].length=3) : Hypermap (occurrenceCount f*6+36) :=
  splice (expandedMap P C) ClauseThreeReverse.map (portsOfSize F C hc j hr P)
    ClauseThreeReverse.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseThreeReverse.edge_pairing)

theorem binary_planar (hr : f[j].length=2) (hg : (expandedMap P C).Planar) :
    (binaryMap F P C hc j hr).Planar := by
  apply planar_sized (expandedMap P C) ClauseTwo.map
    (e := occurrenceCount f*3) (q := 17) (by omega) rfl
    (portsOfSize F C hc j hr P) ClauseTwo.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseTwo.edge_pairing)
    (expanded_edge_pairing P C) ClauseTwo.edge_pairing
  · intro y
    exact reach_trans ClauseTwo.map (ClauseTwo.connected y)
      (reach_symm ClauseTwo.map (ClauseTwo.connected _))
  · rw [order_two F C hc j hr P]
    exact ClauseTwo.route
  · exact ClauseTwo.budget
  · exact hg

theorem ternary_planar (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThree.order)
    (hg : (expandedMap P C).Planar) : (ternaryMap F P C hc j hr).Planar := by
  apply planar_sized (expandedMap P C) ClauseThree.map
    (e := occurrenceCount f*3) (q := 18) (by omega) rfl
    (portsOfSize F C hc j hr P) ClauseThree.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseThree.edge_pairing)
    (expanded_edge_pairing P C) ClauseThree.edge_pairing
  · intro y
    exact reach_trans ClauseThree.map (ClauseThree.connected y)
      (reach_symm ClauseThree.map (ClauseThree.connected _))
  · rw [ho]
    exact ClauseThree.route
  · exact ClauseThree.budget
  · exact hg

theorem ternary_reverse_planar (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThreeReverse.order)
    (hg : (expandedMap P C).Planar) : (ternaryReverseMap F P C hc j hr).Planar := by
  apply planar_sized (expandedMap P C) ClauseThreeReverse.map
    (e := occurrenceCount f*3) (q := 18) (by omega) rfl
    (portsOfSize F C hc j hr P) ClauseThreeReverse.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseThreeReverse.edge_pairing)
    (expanded_edge_pairing P C) ClauseThreeReverse.edge_pairing
  · intro y
    exact reach_trans ClauseThreeReverse.map (ClauseThreeReverse.connected y)
      (reach_symm ClauseThreeReverse.map (ClauseThreeReverse.connected _))
  · rw [ho]
    exact ClauseThreeReverse.route
  · exact ClauseThreeReverse.budget
  · exact hg

theorem ternary_orientation_planar (hr : f[j].length=3) (hg : (expandedMap P C).Planar) :
    ((portsOfSize F C hc j hr P).order=ClauseThree.order ∧ (ternaryMap F P C hc j hr).Planar) ∨
    ((portsOfSize F C hc j hr P).order=ClauseThreeReverse.order ∧
      (ternaryReverseMap F P C hc j hr).Planar) := by
  rcases order_three F C hc j hr P with ho|ho
  · exact Or.inl ⟨ho,ternary_planar F P C hc j hr ho hg⟩
  · exact Or.inr ⟨ho,ternary_reverse_planar F P C hc j hr ho hg⟩

def AllClausesPlanar : Prop := ∀ j : Fin f.length,
  (∃ hr : f[j].length=2, (binaryMap F P C hc j hr).Planar) ∨
  (∃ hr : f[j].length=3,
    ((portsOfSize F C hc j hr P).order=ClauseThree.order ∧ (ternaryMap F P C hc j hr).Planar) ∨
    ((portsOfSize F C hc j hr P).order=ClauseThreeReverse.order ∧
      (ternaryReverseMap F P C hc j hr).Planar))

theorem all_clauses_planar (hg : (expandedMap P C).Planar) : AllClausesPlanar F P C hc := by
  intro j
  rcases F.clause_size j with h2|h3
  · exact Or.inl ⟨h2,binary_planar F P C hc j h2 hg⟩
  · exact Or.inr ⟨h3,ternary_orientation_planar F P C hc j h3 hg⟩

#print axioms binary_planar
#print axioms ternary_planar
#print axioms ternary_reverse_planar
#print axioms ternary_orientation_planar
#print axioms all_clauses_planar

end CPGFormulaClauseReplacement
