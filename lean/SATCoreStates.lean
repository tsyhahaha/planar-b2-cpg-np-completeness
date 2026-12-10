import SATCoreDrawing
import VariablePort
import PortConsequences

/-! Extract truth values from the computed core and rule out an unused zero
clause port. The connector contradiction is assembled in the next module. -/

set_option autoImplicit false

namespace CPGSATCore.Drawing

variable {nv nc no : Nat} {I : Instance nv nc no} (D : Drawing I)

noncomputable def state (v : Fin nv) : Fin 4 → Bool := Classical.choose (D.variable_matching v)

theorem state_spec (v : Fin nv) :
    (∀ r, (D.path (I.variableCenter v)).endpoint (D.state v r) ∈ (D.path (I.rim v r)).piece.trace) ∧
    Instance.RimMatching (D.state v) := Classical.choose_spec (D.variable_matching v)

noncomputable def assignment (v : Fin nv) : Bool := Instance.variableTruth (D.state v)

theorem false_literal_left_forbidden (o : Fin no)
    (hfalse : D.assignment (I.var o) ≠ I.positive o) :
    ∀ r, (r = I.variablePort o ∨ r = CPGCycleEndpoint.right (I.variablePort o)) → ∀ b,
      (D.path (I.rim (I.var o) r)).endpoint b ∉ (D.path (I.connector o 0)).piece.trace := by
  have false_sign : Instance.variableTruth (D.state (I.var o)) ≠
      decide ((I.variablePort o).val%2 = 0) := by simpa [assignment,I.sign_correct o] using hfalse
  have zero := Instance.false_literal_zero_port (D.state (I.var o)) (D.state_spec (I.var o)).2
    (I.variablePort o) false_sign
  have on_left := (D.state_spec (I.var o)).1 (I.variablePort o)
  have on_right := (D.state_spec (I.var o)).1 (CPGCycleEndpoint.right (I.variablePort o))
  rw [← zero] at on_right
  exact CPGVariableWheel.zero_port_endpoints_forbidden D.representation
    (fun r => D.embed (I.rim (I.var o) r)) (D.injective.comp (I.rim_injective (I.var o)))
    (fun r s => (D.shape _ _).trans (I.rim_shape (I.var o) r s))
    (fun r => D.blocked (I.rim (I.var o) r))
    (fun r w h => D.free (I.rim (I.var o) r) (I.rim_needsFree (I.var o) r) w h)
    (I.variablePort o) (D.embed (I.variableCenter (I.var o))) (D.embed (I.connector o 0))
    (D.ne (I.variable_center_ne_connector (I.var o) o 0))
    (fun r => D.ne (Ne.symm (I.rim_ne_connector (I.var o) r o 0)))
    (D.nonedge (I.variable_center_nonedge o))
    (fun r hl hr => D.nonedge (I.other_rim_nonedge o r hl hr))
    (D.state (I.var o) (I.variablePort o)) on_left on_right

theorem zero_clause_forbidden (c : Fin nc) (i : Fin 3) (zero : D.ZeroClausePort c i)
    (t : I.Vertex) (outside : ∀ a, I.port c i a ≠ t)
    (center_ne : I.clauseCenter c ≠ t) (nonedge : I.adj (I.clauseCenter c) t = false) :
    ∀ a b, (D.path (I.port c i a)).endpoint b ∉ (D.path t).piece.trace := by
  intro a
  obtain ⟨b,hb,hon⟩ := zero a
  exact CPGPortConsumption.free_and_occupied_forbid_both D.representation
    (D.embed (I.port c i a)) (D.embed (I.clauseCenter c)) (D.embed t)
    (D.blocked (I.port c i a)) b hb
    (D.free (I.port c i a) (I.port_needsFree c i a) (D.embed t) (D.ne (Ne.symm (outside a))))
    hon (D.ne center_ne) (D.nonedge nonedge)

theorem port_pair_distinct (c : Fin nc) (i : Fin 3) :
    D.embed (I.port c i false) ≠ D.embed (I.port c i true) := by
  apply D.ne
  intro he
  have h : (i,false) = (i,true) := I.port_injective c he
  simp at h

theorem zero_port_has_occurrence (c : Fin nc) (i : Fin 3) (zero : D.ZeroClausePort c i) :
    ∃ o, (I.clause o,I.clausePort o) = (c,i) := by
  classical
  by_contra none
  let d : I.Dummy := ⟨(c,i),fun o he => none ⟨o,he⟩⟩
  have forbid := D.zero_clause_forbidden c i zero (I.terminator d)
    (fun a => I.port_ne_terminator c i a d) (I.clause_center_ne_terminator c d)
    (I.terminator_center_nonedge c d)
  exact CPGPortConsumption.free_terminal_cannot_meet_zero_port D.representation
    (D.embed (I.terminator d)) (D.embed (I.port c i false)) (D.embed (I.port c i true))
    (D.port_pair_distinct c i)
    (D.edge (I.terminator_incidence d false)) (D.edge (I.terminator_incidence d true))
    (forbid false) (forbid true) (D.blocked (I.terminator d))
    (D.free (I.terminator d) (I.terminator_needsFree d) (D.embed (I.port c i false))
      (D.ne (I.port_ne_terminator c i false d)))
    (D.free (I.terminator d) (I.terminator_needsFree d) (D.embed (I.port c i true))
      (D.ne (I.port_ne_terminator c i true d)))

#print axioms false_literal_left_forbidden
#print axioms zero_clause_forbidden
#print axioms zero_port_has_occurrence

end CPGSATCore.Drawing
