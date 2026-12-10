import FormulaClausePortIndex
import NormalizedClausePorts
import SmallPortOrders

/-! Original source clauses get their actual induced cyclic port order from
the same source permutation, with no choice of a different embedding. -/

set_option autoImplicit false

namespace CPGFormulaClausePorts
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGMultiportBoundary CPGCyclePortRestriction CPGFormulaClausePortIndex
open CPGNormalizedIncidenceRotation CPGCorePortPatches

variable {K : Nat} {f : CNF} (F : Formula K f)
  (C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (j : Fin f.length)

include hc in
theorem clause_rotate (x : Fin (occurrenceCount f)) :
    F.satInput.source.clause (C x)=F.satInput.source.clause x :=
  ((hc x (C x)).mp ⟨1,rfl⟩).symm

include hc in
theorem closed (i : Fin f[j].length) :
    ∃ k, (occurrencePorts F j).dart k=C ((occurrencePorts F j).dart i) := by
  apply covers F j
  rw [clause_rotate F C hc]
  exact F.clauseOccurrence_clause j i

noncomputable def restriction : Restriction C (occurrencePorts F j) :=
  restrict C (occurrencePorts F j) (closed F C hc j)

include hc in
theorem same (i k : Fin f[j].length) :
    Orbit C ((occurrencePorts F j).dart i) ((occurrencePorts F j).dart k) := by
  apply (hc _ _).mpr
  exact (F.clauseOccurrence_clause j i).trans (F.clauseOccurrence_clause j k).symm

def root : Fin f[j].length := ⟨0,by have := F.clause_size j; omega⟩

noncomputable def ports (P : Equiv.Perm (Fin (occurrenceCount f))) :
    NodePorts (expandedMap P C) f[j].length :=
  CPGNormalizedClausePorts.ports P C (occurrencePorts F j) (restriction F C hc j)
    (root F j) (same F C hc j (root F j))

theorem order_no_fixed (P : Equiv.Perm (Fin (occurrenceCount f))) (i : Fin f[j].length) :
    (ports F C hc j P).order i≠i := by
  apply (restriction F C hc j).no_fixed
  · have := F.clause_size j
    omega
  · exact same F C hc j

noncomputable def portsOfSize {r : Nat} (hr : f[j].length=r)
    (P : Equiv.Perm (Fin (occurrenceCount f))) : NodePorts (expandedMap P C) r :=
  hr ▸ ports F C hc j P

theorem sized_no_fixed {r : Nat} (hr : f[j].length=r)
    (P : Equiv.Perm (Fin (occurrenceCount f))) (i : Fin r) :
    (portsOfSize F C hc j hr P).order i≠i := by
  subst r
  exact order_no_fixed F C hc j P i

theorem order_two (hr : f[j].length=2) (P : Equiv.Perm (Fin (occurrenceCount f))) :
    (portsOfSize F C hc j hr P).order=ClauseTwo.order :=
  CPGSmallPortOrders.two _ (sized_no_fixed F C hc j hr P)

theorem order_three (hr : f[j].length=3) (P : Equiv.Perm (Fin (occurrenceCount f))) :
    (portsOfSize F C hc j hr P).order=ClauseThree.order ∨
    (portsOfSize F C hc j hr P).order=ClauseThreeReverse.order :=
  CPGSmallPortOrders.three _ (sized_no_fixed F C hc j hr P)

#print axioms restriction
#print axioms ports
#print axioms order_no_fixed
#print axioms order_two
#print axioms order_three

end CPGFormulaClausePorts
