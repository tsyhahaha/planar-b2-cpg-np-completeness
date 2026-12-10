import MultiportPlanarity
import NormalizedVariablePorts
import NormalizedImplicationPorts

/-! Actual single-node replacements in the normalized incidence map, using
the certified original variable and implication-clause patches. These are
single replacement theorems, not the still-missing whole-core assembly. -/

set_option autoImplicit false

namespace CPGCorePortReplacement
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMultiportBoundary
open CPGMultiportSplice CPGMultiportFaces CPGCorePortPatches CPGNormalizedIncidenceRotation

theorem planar_sized {n m e q r f : Nat} (G : Hypermap n) (Q : Hypermap m)
    (hn : n=2*e) (hm : m=2*q) (A : NodePorts G r) (B : LeafPorts Q r)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge)
    (connected : ∀ y, Reach Q y (B.dart A.root))
    (R : FaceRoute Q B A.order f) (budget : q+1≤cycleCount Q.node+f)
    (hg : G.Planar) : (splice G Q A B he hq).Planar := by
  subst n
  subst m
  exact CPGMultiportPlanarity.planar G Q A B he hq hG hQ connected R budget hg

variable {n : Nat} (P C : Equiv.Perm (Fin n)) (o : Fin n)

def positiveMap : Hypermap (n*6+34) :=
  splice (expandedMap P C) VariablePositive.map (CPGNormalizedVariablePorts.ports P C o)
    VariablePositive.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive VariablePositive.edge_pairing)

def negativeMap : Hypermap (n*6+34) :=
  splice (expandedMap P C) VariableNegative.map (CPGNormalizedVariablePorts.ports P C o)
    VariableNegative.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive VariableNegative.edge_pairing)

def implicationMap : Hypermap (n*6+34) :=
  splice (expandedMap P C) ClauseTwo.map (CPGNormalizedImplicationPorts.ports P C o)
    ClauseTwo.ports (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseTwo.edge_pairing)

theorem positive_planar (hg : (expandedMap P C).Planar) : (positiveMap P C o).Planar := by
  apply planar_sized (expandedMap P C) VariablePositive.map
    (e := n*3) (q := 17) (by omega) rfl
    (CPGNormalizedVariablePorts.ports P C o) VariablePositive.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive VariablePositive.edge_pairing)
    (expanded_edge_pairing P C) VariablePositive.edge_pairing
    VariablePositive.connected VariablePositive.route VariablePositive.budget hg

theorem negative_planar (hg : (expandedMap P C).Planar) : (negativeMap P C o).Planar := by
  apply planar_sized (expandedMap P C) VariableNegative.map
    (e := n*3) (q := 17) (by omega) rfl
    (CPGNormalizedVariablePorts.ports P C o) VariableNegative.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive VariableNegative.edge_pairing)
    (expanded_edge_pairing P C) VariableNegative.edge_pairing
    VariableNegative.connected VariableNegative.route VariableNegative.budget hg

theorem implication_planar (hg : (expandedMap P C).Planar) : (implicationMap P C o).Planar := by
  apply planar_sized (expandedMap P C) ClauseTwo.map
    (e := n*3) (q := 17) (by omega) rfl
    (CPGNormalizedImplicationPorts.ports P C o) ClauseTwo.ports
    (graphEdge_involutive (expanded_edge_pairing P C))
    (graphEdge_involutive ClauseTwo.edge_pairing)
    (expanded_edge_pairing P C) ClauseTwo.edge_pairing
    ClauseTwo.connected ClauseTwo.route ClauseTwo.budget hg

#print axioms planar_sized
#print axioms positive_planar
#print axioms negative_planar
#print axioms implication_planar

end CPGCorePortReplacement
