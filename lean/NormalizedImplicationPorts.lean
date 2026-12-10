import NormalizedIncidenceRotation
import CorePortPatchCertificates
import SATNormalization

/-! The original two implication-clause ports, with their actual endpoint
orientation and original clause slot numbers, in the normalized map. -/

set_option autoImplicit false

namespace CPGNormalizedImplicationPorts
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMultiportBoundary
open CPGNormalizedIncidenceRotation CPGCorePortPatches CPGSATNormalization

variable {n : Nat} (P C : Equiv.Perm (Fin n))

def portDart (o : Fin n) (i : Fin 2) : Fin (n*6) := ![dart o 3,dart o 4] i

def index (o : Fin n) (d : Fin (n*6)) : Option (Fin 2) :=
  let z := finProdFinEquiv.symm d
  ![none,none,none,if z.1=o then some 0 else none,if z.1=o then some 1 else none,none] z.2

@[simp] theorem index_dart (o p : Fin n) (s : Fin 6) : index o (dart p s)=
    ![none,none,none,if p=o then some 0 else none,if p=o then some 1 else none,none] s := by
  simp [index,dart]

theorem index_spec (o : Fin n) (d : Fin (n*6)) (i : Fin 2) :
    index o d=some i ↔ portDart o i=d := by
  obtain ⟨⟨p,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index o (dart p s)=some i ↔ portDart o i=dart p s
  fin_cases s <;> fin_cases i <;> simp [portDart,dart_injective,eq_comm]

theorem rotate (o : Fin n) (d : Fin (n*6)) :
    index o ((expandedMap P C).node d)=(index o d).map ClauseTwo.order := by
  obtain ⟨⟨p,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index o (lift (expandedNode P C) (dart p s))=(index o (dart p s)).map _
  fin_cases s <;> simp [expandedNode,lift,dart,index,ClauseTwo.order]

def ports (o : Fin n) : NodePorts (expandedMap P C) 2 where
  dart := portDart o
  index := index o
  index_spec := index_spec o
  order := ClauseTwo.order
  root := 0
  same := by
    intro i
    fin_cases i
    · exact orbit_refl _ _
    · exact ⟨1,by simpa [portDart,iterate] using (implication_pair P C o).1⟩
  rotate := rotate P C o

def occurrence (o : Fin n) (i : Fin 2) : Fin n × Fin 3 := ![(o,1),(o,2)] i

theorem actual_clause {nv nc : Nat} (S : Input nv nc n) (o : Fin n) (i : Fin 2) :
    (S.normalized P).clause (finProdFinEquiv (occurrence o i))=finSumFinEquiv (Sum.inr o) := by
  change finSumFinEquiv (S.rawClause (finProdFinEquiv.symm (finProdFinEquiv (occurrence o i))))=_
  rw [Equiv.symm_apply_apply]
  fin_cases i <;> simp [occurrence,Input.rawClause]

theorem actual_port {nv nc : Nat} (S : Input nv nc n) (o : Fin n) (i : Fin 2) :
    (S.normalized P).clausePort (finProdFinEquiv (occurrence o i))=Fin.castSucc i := by
  change S.rawClausePort (finProdFinEquiv.symm (finProdFinEquiv (occurrence o i)))=_
  rw [Equiv.symm_apply_apply]
  fin_cases i <;> simp [occurrence,Input.rawClausePort]

theorem incidence_dart (o : Fin n) (i : Fin 2) :
    (portDart o i).val=2*(finProdFinEquiv (occurrence o i)).val+(if i=0 then 1 else 0) := by
  fin_cases i <;> simp [portDart,occurrence,dart_val,finProdFinEquiv] <;> omega

#print axioms ports
#print axioms actual_clause
#print axioms actual_port
#print axioms incidence_dart

end CPGNormalizedImplicationPorts
