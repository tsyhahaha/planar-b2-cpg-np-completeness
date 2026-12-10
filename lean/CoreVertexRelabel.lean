import BookCoreCertificateData
import ConnectorLabels

/-! Explicit source-vertex to local-path indices. The finite adjacency
identities account for wheel symmetries and clause matching permutations;
the internal connector index accounts for traversal reversal. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace CPGCoreVertexRelabel
open CPGCoordinateCertificate CPGCoreTemplateCoverage CPGCoreTemplateSymmetry

def inverseVertex (s : Fin 8) (v : Fin 4) : Fin 4 :=
  ⟨(if s.val < 4 then 4-s.val+v.val else s.val%4+5-v.val)%4,Nat.mod_lt _ (by decide)⟩

theorem vertex_inverse : ∀ s : Fin 8, ∀ v : Fin 4,
    CPGCoreTemplateRelabel.vertex s (inverseVertex s v) = v := by decide

def wheelIndex (s : Fin 8) (v : Fin 5) : Fin 8 :=
  if h : v.val < 4 then ⟨(inverseVertex s ⟨v.val,h⟩).val,by
    have hi := (inverseVertex s ⟨v.val,h⟩).isLt; omega⟩ else 4

theorem wheelIndex_injective : ∀ s : Fin 8, Function.Injective (wheelIndex s) := by decide
theorem wheelIndex_lt : ∀ s : Fin 8, ∀ v : Fin 5, (wheelIndex s v).val < 5 := by decide
theorem wheelIndex_rim_lt : ∀ s : Fin 8, ∀ v : Fin 5, v.val < 4 → (wheelIndex s v).val < 4 := by decide

def clauseIndex (m : Fin 6) (v : Fin 7) : Fin 10 :=
  if h : v.val < 6 then
    ⟨2*(permutation m ⟨v.val/2,by omega⟩).val+v.val%2,by
      have hi := (permutation m ⟨v.val/2,by omega⟩).isLt; omega⟩
  else 6

theorem clauseIndex_injective : ∀ m : Fin 6, Function.Injective (clauseIndex m) := by decide
theorem clauseIndex_lt : ∀ m : Fin 6, ∀ v : Fin 7, (clauseIndex m v).val < 7 := by decide
theorem clauseIndex_core_lt : ∀ m : Fin 6, ∀ v : Fin 7,
    v.val < 6 → (clauseIndex m v).val < 6 := by decide

def variableAdj (i : Fin 4) (v w : Fin 8) : Bool :=
  drawingAdj 8 (CPGLocalCoreTemplates.edges ⟨i.val,by omega⟩) v w

def clauseAdj (i : Fin 2) (v w : Fin 10) : Bool :=
  drawingAdj 10 (CPGLocalCoreTemplates.edges ⟨i.val+4,by omega⟩) v w

theorem wheel_shape : ∀ i : Fin 4, ∀ s : Fin 8, ∀ v w : Fin 5,
    variableAdj i (wheelIndex s v) (wheelIndex s w) = CPGSATCore.Instance.wheelAdj v w := by decide

theorem variable_port_shape : ∀ i : Fin 4, ∀ s : Fin 8, ∀ j : Fin 3, ∀ v : Fin 5,
    variableAdj i (wheelIndex s v) ⟨5+j.val,by omega⟩ =
      decide (v.val = (direction s (slot i j)).val ∨ v.val = ((direction s (slot i j)).val+1)%4) := by decide

theorem variable_ports_nonedge : ∀ i : Fin 4, ∀ j k : Fin 3,
    variableAdj i ⟨5+j.val,by omega⟩ ⟨5+k.val,by omega⟩ = false := by decide

theorem clause_shape : ∀ i : Fin 2, ∀ m : Fin 6, ∀ v w : Fin 7,
    clauseAdj i (clauseIndex m v) (clauseIndex m w) = CPGSATCore.Instance.clauseAdj v w := by decide

theorem clause_port_shape : ∀ i : Fin 2, ∀ m : Fin 6, ∀ j : Fin 3, ∀ v : Fin 7,
    clauseAdj i (clauseIndex m v) ⟨7+(permutation m j).val,by have := (permutation m j).isLt; omega⟩ =
      decide (v.val < 6 ∧ v.val/2 = j.val) := by decide

theorem clause_ports_nonedge : ∀ i : Fin 2, ∀ j k : Fin 3,
    clauseAdj i ⟨7+j.val,by omega⟩ ⟨7+k.val,by omega⟩ = false := by decide

def internalIndex (rev : Bool) (v : Fin 7) (hv : 0 < v.val ∧ v.val < 6) : Fin 5 :=
  if rev then ⟨5-v.val,by omega⟩ else ⟨v.val-1,by omega⟩

theorem internalIndex_correct (rev : Bool) (v : Fin 7) (hv : 0 < v.val ∧ v.val < 6) :
    CPGConnectorChain.internal rev (internalIndex rev v hv) = v := by
  apply Fin.ext
  cases rev <;> simp only [internalIndex,CPGConnectorChain.internal,CPGConnectorChain.label,
    Bool.false_eq_true,if_false,if_true] <;> omega

theorem internalIndex_injective (rev : Bool) (v w : Fin 7)
    (hv : 0 < v.val ∧ v.val < 6) (hw : 0 < w.val ∧ w.val < 6)
    (he : internalIndex rev v hv = internalIndex rev w hw) : v = w := by
  rw [←internalIndex_correct rev v hv,←internalIndex_correct rev w hw,he]

#print axioms vertex_inverse
#print axioms wheelIndex_injective
#print axioms clauseIndex_injective
#print axioms wheel_shape
#print axioms variable_port_shape
#print axioms variable_ports_nonedge
#print axioms clause_shape
#print axioms clause_port_shape
#print axioms clause_ports_nonedge
#print axioms internalIndex_correct
#print axioms internalIndex_injective

end CPGCoreVertexRelabel
