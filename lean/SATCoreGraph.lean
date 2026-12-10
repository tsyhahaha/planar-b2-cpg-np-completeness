import PolylineGeometry
import CycleEndpointForcing
import ConnectorObstruction
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! A computable structured graph map for the normalized SAT core. This file
does not yet serialize the graph, prove polynomial time, or prove the complete
source-to-target equivalence. Dummy vertices exist exactly for unused clause
ports, matching the informal construction. -/

set_option autoImplicit false

namespace CPGSATCore

structure Instance (nv nc no : Nat) where
  var : Fin no → Fin nv
  clause : Fin no → Fin nc
  variablePort : Fin no → Fin 4
  clausePort : Fin no → Fin 3
  positive : Fin no → Bool
  sign_correct : ∀ o, positive o = decide ((variablePort o).val % 2 = 0)
  variable_slots : Function.Injective (fun o => (var o,variablePort o))
  clause_slots : Function.Injective (fun o => (clause o,clausePort o))

namespace Instance

variable {nv nc no : Nat} (I : Instance nv nc no)

def Satisfiable : Prop := ∃ assignment : Fin nv → Bool,
  ∀ c : Fin nc, ∃ o : Fin no, I.clause o = c ∧ assignment (I.var o) = I.positive o

/-- Required later for the published positive geometry; reverse arguments may
hold for the more general occurrence data as well. -/
def NormalForm : Prop :=
  (∀ v : Fin nv, (Finset.univ.filter (fun o => I.var o = v)).card = 3) ∧
  (∀ c : Fin nc, (Finset.univ.filter (fun o => I.clause o = c)).card = 2 ∨
    (Finset.univ.filter (fun o => I.clause o = c)).card = 3)

def Unused (slot : Fin nc × Fin 3) : Prop :=
  ∀ o : Fin no, (I.clause o,I.clausePort o) ≠ slot

instance (slot : Fin nc × Fin 3) : Decidable (I.Unused slot) := by
  unfold Unused
  infer_instance

abbrev Dummy := {slot : Fin nc × Fin 3 // I.Unused slot}
abbrev Vertex := (Fin nv × Fin 5) ⊕ ((Fin nc × Fin 7) ⊕ ((Fin no × Fin 7) ⊕ I.Dummy))

instance : Fintype I.Vertex := by unfold Vertex Dummy; infer_instance

def rim (v : Fin nv) (r : Fin 4) : I.Vertex := .inl (v,⟨r.val,by omega⟩)
def variableCenter (v : Fin nv) : I.Vertex := .inl (v,4)
def portIndex (i : Fin 3) (b : Bool) : Fin 7 :=
  ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩
def port (c : Fin nc) (i : Fin 3) (b : Bool) : I.Vertex := .inr (.inl (c,portIndex i b))
def clauseCenter (c : Fin nc) : I.Vertex := .inr (.inl (c,6))
def connector (o : Fin no) (j : Fin 7) : I.Vertex := .inr (.inr (.inl (o,j)))
def terminator (d : I.Dummy) : I.Vertex := .inr (.inr (.inr d))

def wheelAdj (a b : Fin 5) : Bool := decide (
  (a.val < 4 ∧ b.val < 4 ∧ a.val%2 ≠ b.val%2) ∨
  (a.val = 4 ∧ b.val < 4) ∨ (b.val = 4 ∧ a.val < 4))

def clauseAdj (a b : Fin 7) : Bool := decide (
  (a.val < 6 ∧ b.val < 6 ∧ a.val/2 = b.val/2 ∧ a ≠ b) ∨
  (a.val = 6 ∧ b.val < 6) ∨ (b.val = 6 ∧ a.val < 6))

def connectorVariable (o : Fin no × Fin 7) (v : Fin nv × Fin 5) : Bool := decide (
  o.2 = 0 ∧ I.var o.1 = v.1 ∧
    (v.2.val = (I.variablePort o.1).val ∨ v.2.val = ((I.variablePort o.1).val+1)%4))

def connectorClause (o : Fin no × Fin 7) (c : Fin nc × Fin 7) : Bool := decide (
  o.2 = 6 ∧ I.clause o.1 = c.1 ∧ c.2.val < 6 ∧ c.2.val/2 = (I.clausePort o.1).val)

def terminatorClause (d : I.Dummy) (c : Fin nc × Fin 7) : Bool := decide (
  d.val.1 = c.1 ∧ c.2.val < 6 ∧ c.2.val/2 = d.val.2.val)

def adj : I.Vertex → I.Vertex → Bool
  | .inl (v,a), .inl (w,b) => decide (v = w) && wheelAdj a b
  | .inr (.inl (c,a)), .inr (.inl (d,b)) => decide (c = d) && clauseAdj a b
  | .inr (.inr (.inl (o,a))), .inr (.inr (.inl (p,b))) =>
      decide (o = p) && CPGConnector.adjacent a b
  | .inl v, .inr (.inr (.inl o)) => I.connectorVariable o v
  | .inr (.inr (.inl o)), .inl v => I.connectorVariable o v
  | .inr (.inl c), .inr (.inr (.inl o)) => I.connectorClause o c
  | .inr (.inr (.inl o)), .inr (.inl c) => I.connectorClause o c
  | .inr (.inl c), .inr (.inr (.inr d)) => I.terminatorClause d c
  | .inr (.inr (.inr d)), .inr (.inl c) => I.terminatorClause d c
  | _, _ => false

/-- Precisely the core vertices that receive an endpoint-eating attachment. -/
def needsFree : I.Vertex → Bool
  | .inl (_,a) => decide (a.val < 4)
  | .inr (.inl (_,a)) => decide (a.val < 6)
  | .inr (.inr (.inl (_,a))) => decide (0 < a.val ∧ a.val < 6)
  | .inr (.inr (.inr _)) => true

theorem no_loop (x : I.Vertex) : I.adj x x = false := by
  have wh : ∀ a : Fin 5, wheelAdj a a = false := by decide
  have ch : ∀ a : Fin 7, clauseAdj a a = false := by decide
  have ph : ∀ a : Fin 7, CPGConnector.adjacent a a = false := by decide
  rcases x with ⟨v,a⟩ | ⟨c,a⟩ | ⟨o,a⟩ | d <;> simp [adj,wh,ch,ph]

theorem symmetric (x y : I.Vertex) : I.adj x y = I.adj y x := by
  have wh : ∀ a b : Fin 5, wheelAdj a b = wheelAdj b a := by decide
  have ch : ∀ a b : Fin 7, clauseAdj a b = clauseAdj b a := by decide
  have ph : ∀ a b : Fin 7, CPGConnector.adjacent a b = CPGConnector.adjacent b a := by decide
  rcases x with ⟨v,a⟩ | ⟨c,a⟩ | ⟨o,a⟩ | d <;>
    rcases y with ⟨w,b⟩ | ⟨e,b⟩ | ⟨q,b⟩ | d' <;> simp [adj,wh,ch,ph,eq_comm]

theorem rim_injective (v : Fin nv) : Function.Injective (I.rim v) := by
  intro r s h
  simp only [rim,Sum.inl.injEq,Prod.mk.injEq,true_and,Fin.mk.injEq] at h
  exact Fin.ext h

theorem portIndex_injective : Function.Injective (fun x : Fin 3 × Bool => portIndex x.1 x.2) := by
  decide

theorem port_injective (c : Fin nc) :
    Function.Injective (fun x : Fin 3 × Bool => I.port c x.1 x.2) := by
  intro x y h
  simp only [port,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and] at h
  exact portIndex_injective h

theorem connector_injective (o : Fin no) : Function.Injective (I.connector o) := by
  intro i j h
  simpa [connector] using h

theorem rim_shape (v : Fin nv) (r s : Fin 4) :
    I.adj (I.rim v r) (I.rim v s) = CPGCycleEndpoint.cycleAdj r s := by
  have h : ∀ r s : Fin 4, wheelAdj ⟨r.val,by omega⟩ ⟨s.val,by omega⟩ =
      CPGCycleEndpoint.cycleAdj r s := by decide
  simpa [adj,rim] using h r s

theorem variable_spokes (v : Fin nv) (r : Fin 4) :
    I.adj (I.variableCenter v) (I.rim v r) = true := by
  simp [adj,variableCenter,rim,wheelAdj,r.isLt]

theorem clause_spokes (c : Fin nc) (i : Fin 3) (b : Bool) :
    I.adj (I.clauseCenter c) (I.port c i b) = true := by
  have h : ∀ i : Fin 3, ∀ b : Bool, clauseAdj 6 (portIndex i b) = true := by decide
  simpa [adj,clauseCenter,port] using h i b

theorem clause_separate (c : Fin nc) (i j : Fin 3) (hne : i ≠ j) (a b : Bool) :
    I.adj (I.port c i a) (I.port c j b) = false := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool,
      clauseAdj (portIndex i a) (portIndex j b) = false := by decide
  simpa [adj,port] using h i j hne a b

theorem connector_shape (o : Fin no) (i j : Fin 7) :
    I.adj (I.connector o i) (I.connector o j) = CPGConnector.adjacent i j := by
  simp [adj,connector]

def RimMatching (s : Fin 4 → Bool) : Prop :=
  (s 0 = s 1 ∧ s 2 = s 3 ∧ s 0 ≠ s 2) ∨
  (s 0 = s 3 ∧ s 1 = s 2 ∧ s 0 ≠ s 1)

def variableTruth (s : Fin 4 → Bool) : Bool := decide (s 0 ≠ s 1)

theorem false_literal_zero_port : ∀ s : Fin 4 → Bool, RimMatching s → ∀ r : Fin 4,
    variableTruth s ≠ decide (r.val%2 = 0) → s r = s (CPGCycleEndpoint.right r) := by
  unfold RimMatching variableTruth
  decide

#print axioms rim_shape
#print axioms clause_separate
#print axioms connector_shape
#print axioms no_loop
#print axioms symmetric
#print axioms false_literal_zero_port

end Instance
end CPGSATCore
