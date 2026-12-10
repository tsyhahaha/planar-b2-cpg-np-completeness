import CorePatchOwners

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-! Original SAT-core adjacency agrees exactly with each finite labelled
wheel/clause patch. The comparisons include nonedges and dummy terminators;
only finite indices are split, while all occurrence data remain arbitrary. -/

namespace CPGCorePatchAdjacency
open CPGSATCore CPGCoreOccurrenceInterfaces CPGCorePortPatchShape
variable {nv nc no : Nat} {I : Instance nv nc no}

theorem variable_adj {v : Fin nv} (D : Variable I v) (x y : Fin 11) :
    I.adj (CPGCorePatchOwners.Variable.label D x) (CPGCorePatchOwners.Variable.label D y)=
      variableAdj (if D.sign then positiveSlots else negativeSlots) x y := by
  cases hs : D.sign <;> fin_cases x <;> fin_cases y <;>
    simp [CPGCorePatchOwners.Variable.label,CPGCorePatchOwners.Variable.decode,
      CPGCorePatchOwners.Variable.relabel,finSumFinEquiv,Fin.addCases,Instance.adj,Instance.connector,
      Instance.connectorVariable,D.var_eq,D.port_eq,hs,variableAdj,variableTip,
      positiveSlots,negativeSlots,Instance.wheelAdj,CPGConnector.adjacent,
      D.occurrence_injective.eq_iff]


theorem binary_adj {c : Fin nc} (D : Clause I c 2) (x y : Fin 12) :
    I.adj (CPGCorePatchOwners.Clause.label D x) (CPGCorePatchOwners.Clause.label D y)=
      clauseAdjacency (r := 2) x y := by
  fin_cases x <;> fin_cases y <;>
    simp [CPGCorePatchOwners.Clause.label,CPGCorePatchOwners.Clause.decode,
      CPGCorePatchOwners.Clause.relabel,finSumFinEquiv,Fin.addCases,finCongr,
      CPGCorePatchOwners.Clause.tip,Clause.dummy,Instance.adj,Instance.connector,
      Instance.terminator,Instance.connectorClause,Instance.terminatorClause,
      D.clause_eq,D.slot_eq,clauseAdjacency,clauseTip,Instance.clauseAdj,
      CPGConnector.adjacent,D.occurrence_injective.eq_iff]

theorem ternary_adj {c : Fin nc} (D : Clause I c 3) (x y : Fin 13) :
    I.adj (CPGCorePatchOwners.Clause.label D x) (CPGCorePatchOwners.Clause.label D y)=
      clauseAdjacency (r := 3) x y := by
  fin_cases x <;> fin_cases y <;>
    simp [CPGCorePatchOwners.Clause.label,CPGCorePatchOwners.Clause.decode,
      CPGCorePatchOwners.Clause.relabel,finSumFinEquiv,Fin.addCases,finCongr,
      CPGCorePatchOwners.Clause.tip,Instance.adj,Instance.connector,
      Instance.connectorClause,
      D.clause_eq,D.slot_eq,clauseAdjacency,clauseTip,Instance.clauseAdj,
      CPGConnector.adjacent,D.occurrence_injective.eq_iff]

theorem clause_adj {c : Fin nc} {r : Nat} (D : Clause I c r) (hr : r=2 ∨ r=3)
    (x y : Fin (10+r)) :
    I.adj (CPGCorePatchOwners.Clause.label D x) (CPGCorePatchOwners.Clause.label D y)=
      clauseAdjacency x y := by
  rcases hr with hr|hr <;> subst r
  · exact binary_adj D x y
  · exact ternary_adj D x y

#print axioms variable_adj
#print axioms binary_adj
#print axioms ternary_adj
#print axioms clause_adj

end CPGCorePatchAdjacency
