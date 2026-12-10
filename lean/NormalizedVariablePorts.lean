import NormalizedIncidenceRotation
import CorePortPatchCertificates

/-! Actual three-dart variable ports in the existing normalized incidence
map. The order is original occurrence, incoming implication, outgoing
implication, including singleton occurrence cycles. -/

set_option autoImplicit false

namespace CPGNormalizedVariablePorts
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMultiportBoundary
open CPGNormalizedIncidenceRotation CPGCorePortPatches

variable {n : Nat} (P C : Equiv.Perm (Fin n))

def portDart (o : Fin n) (i : Fin 3) : Fin (n*6) :=
  ![dart o 0,dart (P.symm o) 5,dart o 2] i

def index (o : Fin n) (d : Fin (n*6)) : Option (Fin 3) :=
  let z := finProdFinEquiv.symm d
  ![if z.1=o then some 0 else none,none,if z.1=o then some 2 else none,
    none,none,if P z.1=o then some 1 else none] z.2

@[simp] theorem index_dart (o p : Fin n) (s : Fin 6) : index P o (dart p s)=
    ![if p=o then some 0 else none,none,if p=o then some 2 else none,
      none,none,if P p=o then some 1 else none] s := by simp [index,dart]

theorem index_spec (o : Fin n) (d : Fin (n*6)) (i : Fin 3) :
    index P o d=some i ↔ portDart P o i=d := by
  obtain ⟨⟨p,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index P o (dart p s)=some i ↔ portDart P o i=dart p s
  have hp : P p=o ↔ P.symm o=p := by
    constructor
    · intro h; rw [←h,Equiv.symm_apply_apply]
    · intro h; rw [←h,Equiv.apply_symm_apply]
  fin_cases s <;> fin_cases i <;> simp [portDart,dart_injective,hp,eq_comm]

theorem rotate (o : Fin n) (d : Fin (n*6)) :
    index P o ((expandedMap P C).node d)=(index P o d).map VariablePositive.order := by
  obtain ⟨⟨p,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change index P o (lift (expandedNode P C) (dart p s))=(index P o (dart p s)).map _
  fin_cases s <;> simp [expandedNode,lift,dart,index,VariablePositive.order]

def ports (o : Fin n) : NodePorts (expandedMap P C) 3 where
  dart := portDart P o
  index := index P o
  index_spec := index_spec P o
  order := VariablePositive.order
  root := 0
  same := by
    intro i
    fin_cases i
    · exact orbit_refl _ _
    · exact ⟨1,by simpa [portDart,iterate] using (variable_triangle P C o).1⟩
    · exact ⟨2,by simp [portDart,iterate,expandedMap,expandedNode,lift,dart]⟩
  rotate := rotate P C o

theorem negative_order (o : Fin n) : (ports P C o).order=VariableNegative.order := rfl

#print axioms index_spec
#print axioms rotate
#print axioms ports
#print axioms negative_order

end CPGNormalizedVariablePorts
