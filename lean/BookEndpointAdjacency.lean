import BookConnectorAdjacency

/-! Local-core and terminal adjacencies after applying the exact source
vertex labels. In particular the selected wheel port is the original SAT
port, not merely a geometrically compatible direction. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoreVertexRelabel CPGCoreTemplateCoverage CPGCoreTemplateSymmetry CPGTemplatePortSelection

variable {nv nc no : Nat}

theorem variable_end_port_matches (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (e : Incidence no) :
    direction (S.variableTemplate M a (S.incidenceVariable M e)).portMap
      (slot (S.variableTemplate M a (S.incidenceVariable M e)).template (S.variableStubSlot M a e)) =
      S.incidenceVariablePort M e := by
  have h := (selectVariable_spec (a (S.incidenceVariable M e))
    (fun k => S.incidenceVariablePort M (S.atVariable M (S.incidenceVariable M e) k))
    (S.variableDirections M (S.incidenceVariable M e))
    (S.variablePorts_injective M (S.incidenceVariable M e))
    (S.variableDirections_injective M (S.incidenceVariable M e))).2 (variableIndex e)
  exact h.1.trans (congrArg (S.incidenceVariablePort M) (S.atVariable_index M e))

theorem coreContact_variableCores (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v u : Fin no × Fin 5) :
    S.coreContact M a ha (S.variableCoreLabel M a v) (S.variableCoreLabel M a u) =
      (decide (v.1 = u.1) && CPGSATCore.Instance.wheelAdj v.2 u.2) := by
  rcases v with ⟨v,w⟩
  rcases u with ⟨u,z⟩
  change S.coreContact M a ha (.inl (v,wheelIndex (S.variableTemplate M a v).portMap w))
    (.inl (u,wheelIndex (S.variableTemplate M a u).portMap z)) = _
  rw [S.coreContact_variables hm hlevels a ha]
  by_cases hv : v = u
  · subst u
    rw [wheel_shape]
  · simp [hv]

theorem coreContact_clauseCores (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c d : Fin (nc+no) × Fin 7) :
    S.coreContact M a ha (S.clauseCoreLabel M a ha c) (S.clauseCoreLabel M a ha d) =
      (decide (c.1 = d.1) && CPGSATCore.Instance.clauseAdj c.2 d.2) := by
  rcases c with ⟨c,w⟩
  rcases d with ⟨d,z⟩
  unfold clauseCoreLabel
  rw [S.coreContact_clauses hm hlevels a ha]
  by_cases hc : c = d
  · subst d
    rw [clause_shape]
    simp
  · simp [finSumFinEquiv.symm.injective.eq_iff,hc]

theorem coreContact_variableCore_end (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no × Fin 5) (e : Incidence no) :
    S.coreContact M a ha (S.variableCoreLabel M a v) (S.variableEndLabel M a e) =
      decide (v.1 = S.incidenceVariable M e ∧
        (v.2.val = (S.incidenceVariablePort M e).val ∨ v.2.val = ((S.incidenceVariablePort M e).val+1)%4)) := by
  rcases v with ⟨v,w⟩
  change S.coreContact M a ha (.inl (v,wheelIndex (S.variableTemplate M a v).portMap w))
    (.inl (S.incidenceVariable M e,⟨5+(S.variableStubSlot M a e).val,by have := (S.variableStubSlot M a e).isLt; omega⟩)) = _
  rw [S.coreContact_variables hm hlevels a ha]
  by_cases hv : v = S.incidenceVariable M e
  · subst v
    rw [variable_port_shape,S.variable_end_port_matches]
    simp
  · simp [hv]

theorem coreContact_clauseCore_port (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (p : (Fin nc ⊕ Fin no) × Fin 3) :
    S.coreContact M a ha (S.clauseCoreLabel M a ha c) (S.clausePortLabel M a ha p) =
      decide (finSumFinEquiv.symm c.1 = p.1 ∧ c.2.val < 6 ∧ c.2.val/2 = p.2.val) := by
  rcases c with ⟨c,w⟩
  rcases p with ⟨d,j⟩
  change S.coreContact M a ha (.inr (.inl (finSumFinEquiv.symm c,
    clauseIndex (S.clauseTemplate M a ha (finSumFinEquiv.symm c)).matching w)))
    (.inr (.inl (d,⟨7+(permutation (S.clauseTemplate M a ha d).matching j).val,
      by have := (permutation (S.clauseTemplate M a ha d).matching j).isLt; omega⟩))) = _
  rw [S.coreContact_clauses hm hlevels a ha]
  by_cases hc : finSumFinEquiv.symm c = d
  · subst d
    rw [clause_port_shape]
    simp
  · simp [hc]

theorem coreContact_variableEnds (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e f : Incidence no) :
    S.coreContact M a ha (S.variableEndLabel M a e) (S.variableEndLabel M a f) = false := by
  unfold variableEndLabel variablePortPathIndex
  rw [S.coreContact_variables hm hlevels a ha,variable_ports_nonedge]
  simp

theorem coreContact_clausePorts (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (p q : (Fin nc ⊕ Fin no) × Fin 3) :
    S.coreContact M a ha (S.clausePortLabel M a ha p) (S.clausePortLabel M a ha q) = false := by
  unfold clausePortLabel clausePortPathIndex
  rw [S.coreContact_clauses hm hlevels a ha,clause_ports_nonedge]
  simp

#print axioms variable_end_port_matches
#print axioms coreContact_variableCores
#print axioms coreContact_clauseCores
#print axioms coreContact_variableCore_end
#print axioms coreContact_clauseCore_port
#print axioms coreContact_variableEnds
#print axioms coreContact_clausePorts

end CPGBookOccurrenceLayout.Input
