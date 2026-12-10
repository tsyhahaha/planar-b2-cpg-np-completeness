import FormulaClausePorts
import NormalizedPortDisjoint

/-! Exact original clause occurrence/slot identities and port disjointness.
All statements use the existing normalized Instance, including its edge side. -/

set_option autoImplicit false

namespace CPGFormulaClausePortMatching
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGFormulaClausePorts CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

theorem sized_dart {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (i : Fin r) :
    (portsOfSize F C hc j hr P).dart i=dart (F.clauseOccurrence j (Fin.cast hr.symm i)) 1 := by
  subst r
  rfl

theorem actual_clause {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (i : Fin r) :
    (F.satInput.normalized P).clause
      (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3)))=
        finSumFinEquiv (Sum.inl j) := by
  change finSumFinEquiv (F.satInput.rawClause (finProdFinEquiv.symm
    (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3)))))=_
  rw [Equiv.symm_apply_apply]
  simp [CPGSATNormalization.Input.rawClause,F.clauseOccurrence_clause]

theorem actual_slot {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (i : Fin r) :
    ((F.satInput.normalized P).clausePort
      (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3)))).val=i.val := by
  change (F.satInput.rawClausePort (finProdFinEquiv.symm
    (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))))).val=_
  rw [Equiv.symm_apply_apply]
  simpa only [CPGSATNormalization.Input.rawClausePort,ite_true,Fin.val_cast] using
    F.clauseOccurrence_slot j (Fin.cast hr.symm i)

theorem incidence_dart {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (i : Fin r) :
    ((portsOfSize F C hc j hr P).dart i).val=
      2*(finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))).val+1 := by
  rw [sized_dart]
  simp [dart_val,finProdFinEquiv]
  omega

theorem distinct_clauses {r s : Nat} (j k : Fin f.length)
    (hr : f[j].length=r) (hs : f[k].length=s) (hne : j≠k) (i : Fin r) (l : Fin s) :
    (portsOfSize F C hc j hr P).dart i≠(portsOfSize F C hc k hs P).dart l := by
  rw [sized_dart,sized_dart]
  intro h
  have he := (dart_injective.mp h).1
  have hc := congrArg F.satInput.source.clause he
  rw [F.clauseOccurrence_clause,F.clauseOccurrence_clause] at hc
  exact hne hc

theorem variable_disjoint {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (o : Fin (occurrenceCount f)) (i : Fin 3) (k : Fin r) :
    (CPGNormalizedVariablePorts.ports P C o).dart i≠(portsOfSize F C hc j hr P).dart k := by
  rw [sized_dart]
  exact CPGNormalizedPortDisjoint.variable_original P o _ i

theorem implication_disjoint {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (o : Fin (occurrenceCount f)) (i : Fin 2) (k : Fin r) :
    (CPGNormalizedImplicationPorts.ports P C o).dart i≠(portsOfSize F C hc j hr P).dart k := by
  rw [sized_dart]
  exact CPGNormalizedPortDisjoint.implication_original o _ i

#print axioms sized_dart
#print axioms actual_clause
#print axioms actual_slot
#print axioms incidence_dart
#print axioms distinct_clauses
#print axioms variable_disjoint
#print axioms implication_disjoint

end CPGFormulaClausePortMatching
