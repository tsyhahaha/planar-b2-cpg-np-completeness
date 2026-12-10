import SATCoreStates

/-! Complete reverse implication for the explicitly defined SAT core with its
required free endpoints. It imposes no bend bound. The attachment graph map,
forward geometry and computational complexity theorem remain separate. -/

set_option autoImplicit false

namespace CPGSATCore.Drawing

variable {nv nc no : Nat} {I : Instance nv nc no} (D : Drawing I)

theorem zero_clause_literal_true (o : Fin no)
    (zero : D.ZeroClausePort (I.clause o) (I.clausePort o)) :
    D.assignment (I.var o) = I.positive o := by
  by_contra hfalse
  have left_forbid := D.false_literal_left_forbidden o hfalse
  have right_forbid := D.zero_clause_forbidden (I.clause o) (I.clausePort o) zero
    (I.connector o 6) (fun a => I.port_ne_connector (I.clause o) (I.clausePort o) a o 6)
    (I.clause_center_ne_connector (I.clause o) o 6) (I.clause_center_nonedge (I.clause o) o)
  have left_distinct : D.embed (I.rim (I.var o) (I.variablePort o)) ≠
      D.embed (I.rim (I.var o) (CPGCycleEndpoint.right (I.variablePort o))) := by
    apply D.ne
    intro h
    exact CPGCycleEndpoint.edge_distinct (I.variablePort o) (I.rim_injective (I.var o) h)
  have left_unavailable (s : Fin 7) (hs : s ≠ 0) : ∀ b,
      (D.path (I.connector o 0)).endpoint b ∉ (D.path (I.connector o s)).piece.trace := by
    exact CPGPortConsumption.exhausted_endpoint_unavailable D.representation
      (D.embed (I.connector o 0)) (D.embed (I.rim (I.var o) (I.variablePort o)))
      (D.embed (I.rim (I.var o) (CPGCycleEndpoint.right (I.variablePort o))))
      (D.embed (I.connector o s)) left_distinct
      (D.edge (I.left_incidence o).1) (D.edge (I.left_incidence o).2)
      (left_forbid (I.variablePort o) (Or.inl rfl))
      (left_forbid (CPGCycleEndpoint.right (I.variablePort o)) (Or.inr rfl))
      (D.ne (Ne.symm (I.rim_ne_connector (I.var o) (I.variablePort o) o s)))
      (D.ne (Ne.symm (I.rim_ne_connector (I.var o) (CPGCycleEndpoint.right (I.variablePort o)) o s)))
      (D.nonedge (I.variable_port_chain_nonedge (I.var o) (I.variablePort o) o s hs))
      (D.nonedge (I.variable_port_chain_nonedge (I.var o) (CPGCycleEndpoint.right (I.variablePort o)) o s hs))
  have right_unavailable (s : Fin 7) (hs : s ≠ 6) : ∀ b,
      (D.path (I.connector o 6)).endpoint b ∉ (D.path (I.connector o s)).piece.trace := by
    exact CPGPortConsumption.exhausted_endpoint_unavailable D.representation
      (D.embed (I.connector o 6)) (D.embed (I.port (I.clause o) (I.clausePort o) false))
      (D.embed (I.port (I.clause o) (I.clausePort o) true)) (D.embed (I.connector o s))
      (D.port_pair_distinct (I.clause o) (I.clausePort o))
      (D.edge (I.right_incidence o false)) (D.edge (I.right_incidence o true))
      (right_forbid false) (right_forbid true)
      (D.ne (Ne.symm (I.port_ne_connector (I.clause o) (I.clausePort o) false o s)))
      (D.ne (Ne.symm (I.port_ne_connector (I.clause o) (I.clausePort o) true o s)))
      (D.nonedge (I.clause_port_chain_nonedge (I.clause o) (I.clausePort o) false o s hs))
      (D.nonedge (I.clause_port_chain_nonedge (I.clause o) (I.clausePort o) true o s hs))
  apply CPGConnector.impossible_exhausted_connector D.representation
    (fun r => D.embed (I.connector o r)) (D.injective.comp (I.connector_injective o))
    (fun r s => (D.shape _ _).trans (I.connector_shape o r s))
    (fun r => D.blocked (I.connector o r))
  intro r s hne b bad
  by_cases h0 : r = 0
  · subst r
    exact left_unavailable s (Ne.symm hne) b
  · by_cases h6 : r = 6
    · subst r
      exact right_unavailable s (Ne.symm hne) b
    · have bit : b = D.blocked (I.connector o r) := by
        rcases bad with h|h|h
        · exact False.elim (h0 h)
        · exact False.elim (h6 h)
        · exact h
      rw [bit]
      exact D.free (I.connector o r) (I.connector_needsFree o r h0 h6)
        (D.embed (I.connector o s)) (D.ne (fun h => hne (I.connector_injective o h).symm))

include D in
theorem core_sound : I.Satisfiable := by
  refine ⟨D.assignment,?_⟩
  intro c
  obtain ⟨i,zero⟩ := D.exists_zero_clause_port c
  obtain ⟨o,slot⟩ := D.zero_port_has_occurrence c i zero
  have hc : I.clause o = c := congrArg Prod.fst slot
  have hi : I.clausePort o = i := congrArg Prod.snd slot
  have correct := D.zero_clause_literal_true o (by simpa [hc,hi] using zero)
  exact ⟨o,hc,correct⟩

#print axioms zero_clause_literal_true
#print axioms core_sound

end CPGSATCore.Drawing
