import CyclePortRestriction
import NormalizedIncidenceRotation

/-! Lift a closed indexed clause occurrence set to the original normalized
clause darts. The source permutation's actual induced order is retained. -/

set_option autoImplicit false

namespace CPGNormalizedClausePorts
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMultiportBoundary
open CPGNormalizedIncidenceRotation CPGCyclePortRestriction

variable {n r : Nat} (P C : Equiv.Perm (Fin n)) (A : Ports n r)
  (R : Restriction C A)

def portDart (i : Fin r) : Fin (n*6) := dart (A.dart i) 1

def index (d : Fin (n*6)) : Option (Fin r) :=
  let z := finProdFinEquiv.symm d
  if z.2=1 then A.index z.1 else none

@[simp] theorem index_dart (o : Fin n) (s : Fin 6) :
    index A (dart o s)=if s=1 then A.index o else none := by simp [index,dart]

theorem index_spec (d : Fin (n*6)) (i : Fin r) :
    index A d=some i ↔ portDart A i=d := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index A (dart o s)=some i ↔ portDart A i=dart o s
  fin_cases s <;> simp [portDart,dart_injective,A.index_spec]

theorem rotate (d : Fin (n*6)) :
    index A ((expandedMap P C).node d)=(index A d).map R.order := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index A (lift (expandedNode P C) (dart o s))=(index A (dart o s)).map R.order
  fin_cases s <;> simp [expandedNode,lift,dart,index,R.rotate]

def ports (root : Fin r) (same : ∀ i, Orbit C (A.dart root) (A.dart i)) :
    NodePorts (expandedMap P C) r where
  dart := portDart A
  index := index A
  index_spec := index_spec A
  order := R.order
  root := root
  same := by
    intro i
    exact orbit_simulation C (expandedMap P C).node (fun o => dart o 1)
      (fun o => ⟨1,clause_successor P C o⟩) (same i)
  rotate := rotate P C A R

#print axioms ports
#print axioms rotate

end CPGNormalizedClausePorts
