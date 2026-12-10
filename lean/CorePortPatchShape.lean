import CorePortPatchCertificates
import SATCoreGraph

/-! Finite patch edge tables agree with the original wheel/clause adjacency
functions. Tip and leaf indices encode the original connector end/stub pair;
an unused clause tip is retained as its dummy terminator. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGCorePortPatchShape
open CPGSATCore.Instance CPGCorePortPatches

def positiveSlots : Fin 3 → Fin 4 := ![0,2,1]
def negativeSlots : Fin 3 → Fin 4 := ![1,0,3]

def variableTip (slots : Fin 3 → Fin 4) (x y : Fin 11) : Prop :=
  x.val<4 ∧ 5≤y.val ∧ y.val<8 ∧
    (x.val=(slots ⟨(y.val-5)%3,by omega⟩).val ∨
     x.val=((slots ⟨(y.val-5)%3,by omega⟩).val+1)%4)

instance (slots : Fin 3 → Fin 4) (x y : Fin 11) : Decidable (variableTip slots x y) := by
  unfold variableTip
  infer_instance

def variableAdj (slots : Fin 3 → Fin 4) (x y : Fin 11) : Bool :=
  (if hx : x.val<5 then if hy : y.val<5 then wheelAdj ⟨x.val,hx⟩ ⟨y.val,hy⟩ else false else false) ||
  decide (variableTip slots x y ∨ variableTip slots y x ∨
    (5≤x.val ∧ x.val<8 ∧ y.val=x.val+3) ∨ (5≤y.val ∧ y.val<8 ∧ x.val=y.val+3))

def clauseTip {r : Nat} (x y : Fin (10+r)) : Prop :=
  x.val<6 ∧ 7≤y.val ∧ y.val<10 ∧ x.val/2=y.val-7

instance {r : Nat} (x y : Fin (10+r)) : Decidable (clauseTip x y) := by
  unfold clauseTip
  infer_instance

def clauseAdjacency {r : Nat} (x y : Fin (10+r)) : Bool :=
  (if hx : x.val<7 then if hy : y.val<7 then clauseAdj ⟨x.val,hx⟩ ⟨y.val,hy⟩ else false else false) ||
  decide (clauseTip x y ∨ clauseTip y x ∨
    (7≤x.val ∧ x.val<7+r ∧ y.val=x.val+3) ∨ (7≤y.val ∧ y.val<7+r ∧ x.val=y.val+3))

theorem positive_shape : ∀ x y : Fin 11,
    ((x,y) ∈ CPGHalfEdgeTable.edges (e := 17) VariablePositive.EN ∨
      (y,x) ∈ CPGHalfEdgeTable.edges (e := 17) VariablePositive.EN) ↔
      variableAdj positiveSlots x y=true := by
  unfold variableAdj variableTip
  decide

theorem negative_shape : ∀ x y : Fin 11,
    ((x,y) ∈ CPGHalfEdgeTable.edges (e := 17) VariableNegative.EN ∨
      (y,x) ∈ CPGHalfEdgeTable.edges (e := 17) VariableNegative.EN) ↔
      variableAdj negativeSlots x y=true := by
  unfold variableAdj variableTip
  decide

theorem clause_two_shape : ∀ x y : Fin 12,
    ((x,y) ∈ CPGHalfEdgeTable.edges (e := 17) ClauseTwo.EN ∨
      (y,x) ∈ CPGHalfEdgeTable.edges (e := 17) ClauseTwo.EN) ↔
      clauseAdjacency (r := 2) x y=true := by
  unfold clauseAdjacency clauseTip
  decide

theorem clause_three_shape : ∀ x y : Fin 13,
    ((x,y) ∈ CPGHalfEdgeTable.edges (e := 18) ClauseThree.EN ∨
      (y,x) ∈ CPGHalfEdgeTable.edges (e := 18) ClauseThree.EN) ↔
      clauseAdjacency (r := 3) x y=true := by
  unfold clauseAdjacency clauseTip
  decide

theorem clause_reverse_shape : ∀ x y : Fin 13,
    ((x,y) ∈ CPGHalfEdgeTable.edges (e := 18) ClauseThreeReverse.EN ∨
      (y,x) ∈ CPGHalfEdgeTable.edges (e := 18) ClauseThreeReverse.EN) ↔
      clauseAdjacency (r := 3) x y=true := by
  unfold clauseAdjacency clauseTip
  decide

#print axioms positive_shape
#print axioms negative_shape
#print axioms clause_two_shape
#print axioms clause_three_shape
#print axioms clause_reverse_shape

end CPGCorePortPatchShape
