import SATCoreGraph

/-! Local graph interfaces proved from the actual finite-branch adjacency map. -/

set_option autoImplicit false

namespace CPGSATCore.Instance

variable {nv nc no : Nat} (I : Instance nv nc no)

theorem rim_ne_center (v : Fin nv) (r : Fin 4) : I.rim v r ≠ I.variableCenter v := by
  intro h
  have hv : r.val = 4 := by simpa [rim,variableCenter,Fin.ext_iff] using h
  omega

theorem port_ne_center (c : Fin nc) (i : Fin 3) (b : Bool) : I.port c i b ≠ I.clauseCenter c := by
  have h : ∀ i : Fin 3, ∀ b : Bool, portIndex i b ≠ 6 := by decide
  simpa [port,clauseCenter] using h i b

theorem rim_ne_connector (v : Fin nv) (r : Fin 4) (o : Fin no) (j : Fin 7) :
    I.rim v r ≠ I.connector o j := by simp [rim,connector]

theorem port_ne_connector (c : Fin nc) (i : Fin 3) (b : Bool) (o : Fin no) (j : Fin 7) :
    I.port c i b ≠ I.connector o j := by simp [port,connector]

theorem variable_center_ne_connector (v : Fin nv) (o : Fin no) (j : Fin 7) :
    I.variableCenter v ≠ I.connector o j := by simp [variableCenter,connector]

theorem clause_center_ne_connector (c : Fin nc) (o : Fin no) (j : Fin 7) :
    I.clauseCenter c ≠ I.connector o j := by simp [clauseCenter,connector]

theorem port_ne_terminator (c : Fin nc) (i : Fin 3) (b : Bool) (d : I.Dummy) :
    I.port c i b ≠ I.terminator d := by simp [port,terminator]

theorem clause_center_ne_terminator (c : Fin nc) (d : I.Dummy) :
    I.clauseCenter c ≠ I.terminator d := by simp [clauseCenter,terminator]

theorem rim_needsFree (v : Fin nv) (r : Fin 4) : I.needsFree (I.rim v r) = true := by
  simp [rim,needsFree,r.isLt]

theorem port_needsFree (c : Fin nc) (i : Fin 3) (b : Bool) : I.needsFree (I.port c i b) = true := by
  have h : ∀ i : Fin 3, ∀ b : Bool, (portIndex i b).val < 6 := by decide
  simp [port,needsFree,h]

theorem connector_needsFree (o : Fin no) (j : Fin 7) (h0 : j ≠ 0) (h6 : j ≠ 6) :
    I.needsFree (I.connector o j) = true := by
  have a : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have b : j.val ≠ 6 := fun h => h6 (Fin.ext h)
  simp only [connector,needsFree,decide_eq_true_eq]
  omega

theorem terminator_needsFree (d : I.Dummy) : I.needsFree (I.terminator d) = true := rfl

theorem left_incidence (o : Fin no) :
    I.adj (I.connector o 0) (I.rim (I.var o) (I.variablePort o)) = true ∧
    I.adj (I.connector o 0) (I.rim (I.var o) (CPGCycleEndpoint.right (I.variablePort o))) = true := by
  simp [adj,connector,rim,connectorVariable,CPGCycleEndpoint.right]

theorem right_incidence (o : Fin no) (b : Bool) :
    I.adj (I.connector o 6) (I.port (I.clause o) (I.clausePort o) b) = true := by
  have h : ∀ i : Fin 3, ∀ b : Bool, (portIndex i b).val < 6 ∧
      (portIndex i b).val/2 = i.val := by decide
  simp [adj,connector,port,connectorClause,(h (I.clausePort o) b).1,(h (I.clausePort o) b).2]

theorem variable_center_nonedge (o : Fin no) :
    I.adj (I.variableCenter (I.var o)) (I.connector o 0) = false := by
  have a : (I.variablePort o).val < 4 := (I.variablePort o).isLt
  have b : ((I.variablePort o).val+1)%4 < 4 := Nat.mod_lt _ (by decide)
  simp [adj,variableCenter,connector,connectorVariable]
  omega

theorem other_rim_nonedge (o : Fin no) (r : Fin 4)
    (hl : r ≠ I.variablePort o) (hr : r ≠ CPGCycleEndpoint.right (I.variablePort o)) :
    I.adj (I.rim (I.var o) r) (I.connector o 0) = false := by
  have a : r.val ≠ (I.variablePort o).val := fun h => hl (Fin.ext h)
  have b : r.val ≠ ((I.variablePort o).val+1)%4 := fun h => hr (Fin.ext h)
  simp [adj,rim,connector,connectorVariable,a,b]

theorem variable_port_chain_nonedge (v : Fin nv) (r : Fin 4) (o : Fin no) (j : Fin 7)
    (hne : j ≠ 0) : I.adj (I.rim v r) (I.connector o j) = false := by
  simp [adj,rim,connector,connectorVariable,hne]

theorem clause_port_chain_nonedge (c : Fin nc) (i : Fin 3) (b : Bool) (o : Fin no) (j : Fin 7)
    (hne : j ≠ 6) : I.adj (I.port c i b) (I.connector o j) = false := by
  simp [adj,port,connector,connectorClause,hne]

theorem clause_center_nonedge (c : Fin nc) (o : Fin no) :
    I.adj (I.clauseCenter c) (I.connector o 6) = false := by
  simp [adj,clauseCenter,connector,connectorClause]

theorem terminator_incidence (d : I.Dummy) (b : Bool) :
    I.adj (I.terminator d) (I.port d.val.1 d.val.2 b) = true := by
  have h : ∀ i : Fin 3, ∀ b : Bool, (portIndex i b).val < 6 ∧
      (portIndex i b).val/2 = i.val := by decide
  simp [adj,terminator,port,terminatorClause,(h d.val.2 b).1,(h d.val.2 b).2]

theorem terminator_center_nonedge (c : Fin nc) (d : I.Dummy) :
    I.adj (I.clauseCenter c) (I.terminator d) = false := by
  simp [adj,clauseCenter,terminator,terminatorClause]

#print axioms left_incidence
#print axioms other_rim_nonedge
#print axioms right_incidence
#print axioms terminator_incidence

end CPGSATCore.Instance
