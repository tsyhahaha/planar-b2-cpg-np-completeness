import VariableIncidencePorts
import TemplatePortSelection

/-! Select the actual local templates from a satisfying assignment. This
establishes terminal values and directions, including the connector's forbidden
00 case; it does not yet place or perturb the global connecting polylines. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoreTemplateCoverage CPGCoreTemplateSymmetry CPGCoreTemplatePorts
open CPGTemplatePortSelection CPGVariableCycleRouting

variable {nv nc no : Nat}

def variableIndex : Incidence no → Fin 3
  | .inl _ => 0
  | .inr (_,b) => if b then 2 else 1

theorem atVariable_index (S : Input nv nc no) (M : Int) (e : Incidence no) :
    S.atVariable M (S.incidenceVariable M e) (variableIndex e) = e := by
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> simp [atVariable,incidenceVariable,variableIndex,Layout.chosen]

theorem incidence_sign_correct (S : Input nv nc no) (M : Int) (e : Incidence no) :
    S.incidencePositive e = decide ((S.incidenceVariablePort M e).val%2 = 0) := by
  simpa only [S.incidence_positive_matches,S.incidence_variable_port_matches] using
    (S.normalized M).sign_correct (Incidence.index e)

def variableTemplate (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) : VariableChoice :=
  selectVariable (a v) (fun k => S.incidenceVariablePort M (S.atVariable M v k))
    (S.variableDirections M v) (S.variablePorts_injective M v) (S.variableDirections_injective M v)

def variableValue (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) : Bool :=
  let c := S.variableTemplate M a (S.incidenceVariable M e)
  value ⟨c.template.val,by omega⟩ (permutation c.matching (variableIndex e))

theorem variableValue_eq (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) :
    S.variableValue M a e = (a (S.incidenceVariable M e) == S.incidencePositive e) := by
  have h := selectVariable_value (a (S.incidenceVariable M e))
    (fun k => S.incidenceVariablePort M (S.atVariable M (S.incidenceVariable M e) k))
    (S.variableDirections M (S.incidenceVariable M e))
    (S.variablePorts_injective M (S.incidenceVariable M e))
    (S.variableDirections_injective M (S.incidenceVariable M e)) (variableIndex e)
  exact h.trans (by rw [S.atVariable_index,←S.incidence_sign_correct])

theorem variableTemplate_directions (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (v : Fin no) (k : Fin 3) :
    let c := S.variableTemplate M a v
    direction c.spatial (baseDirection ⟨c.template.val,by omega⟩ (permutation c.matching k)) =
      S.variableDirections M v k :=
  ((selectVariable_spec (a v) _ _ (S.variablePorts_injective M v)
    (S.variableDirections_injective M v)).2 k).2

def Satisfies (S : Input nv nc no) (M : Int) (a : Fin no → Bool) : Prop :=
  ∀ c : Fin (nc+no), ∃ r, (S.normalized M).clause r = c ∧
    a ((S.normalized M).var r) = (S.normalized M).positive r

def witness (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no)) : Fin (no*3) :=
  (Finset.univ.filter (fun r => (S.normalized M).clause r = c ∧
    a ((S.normalized M).var r) = (S.normalized M).positive r)).min' (by
      obtain ⟨r,hr⟩ := ha c
      exact ⟨r,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hr⟩)

theorem witness_spec (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no)) :
    (S.normalized M).clause (S.witness M a ha c) = c ∧
    a ((S.normalized M).var (S.witness M a ha c)) = (S.normalized M).positive (S.witness M a ha c) := by
  have h : (Finset.univ.filter (fun r => (S.normalized M).clause r = c ∧
      a ((S.normalized M).var r) = (S.normalized M).positive r)).Nonempty := by
    obtain ⟨r,hr⟩ := ha c
    exact ⟨r,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hr⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

def zeroPort (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) : Fin 3 :=
  (S.normalized M).clausePort (S.witness M a ha (finSumFinEquiv c))

theorem zero_port_true (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (hz : S.incidenceClausePort e = S.zeroPort M a ha (S.incidenceClause e)) :
    a (S.incidenceVariable M e) = S.incidencePositive e := by
  have hw := S.witness_spec M a ha (finSumFinEquiv (S.incidenceClause e))
  have hc : (S.normalized M).clause (Incidence.index e) =
      (S.normalized M).clause (S.witness M a ha (finSumFinEquiv (S.incidenceClause e))) :=
    (S.incidence_clause_matches M e).trans hw.1.symm
  have hp : (S.normalized M).clausePort (Incidence.index e) =
      (S.normalized M).clausePort (S.witness M a ha (finSumFinEquiv (S.incidenceClause e))) :=
    (S.incidence_clause_port_matches M e).trans hz
  have he := (S.normalized M).clause_slots (Prod.ext hc hp)
  have ht := hw.2
  rw [←he,S.incidence_variable_matches,S.incidence_positive_matches] at ht
  exact ht

theorem zero_port_occupied (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) :
    ∃ e, S.incidenceClause e = c ∧ S.incidenceClausePort e = S.zeroPort M a ha c := by
  let r := S.witness M a ha (finSumFinEquiv c)
  let e := Incidence.index.symm r
  have he : Incidence.index e = r := Incidence.index.apply_symm_apply r
  refine ⟨e,?_,?_⟩
  · apply finSumFinEquiv.injective
    rw [←S.incidence_clause_matches M e,he]
    exact (S.witness_spec M a ha _).1
  · rw [←S.incidence_clause_port_matches M e,he]
    rfl

def clauseTemplate (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) : ClauseChoice :=
  selectClause (S.zeroPort M a ha c) (S.clauseDirections M c) (S.clauseDirections_injective M c)

def clauseValue (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : Bool :=
  let c := S.clauseTemplate M a ha (S.incidenceClause e)
  value ⟨c.template.val+4,by omega⟩ (permutation c.matching (S.incidenceClausePort e))

theorem clauseValue_eq (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    S.clauseValue M a ha e = decide (S.incidenceClausePort e ≠ S.zeroPort M a ha (S.incidenceClause e)) :=
  selectClause_value _ _ (S.clauseDirections_injective M _) _

theorem clauseTemplate_directions (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (c : Fin nc ⊕ Fin no) (k : Fin 3) :
    let t := S.clauseTemplate M a ha c
    direction t.spatial (baseDirection ⟨t.template.val+4,by omega⟩ (permutation t.matching k)) =
      S.clauseDirections M c k :=
  (selectClause_spec _ _ (S.clauseDirections_injective M c)).2 k

theorem connector_compatible (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (e : Incidence no) :
    S.variableValue M a e = true ∨ S.clauseValue M a ha e = true := by
  by_cases hz : S.incidenceClausePort e = S.zeroPort M a ha (S.incidenceClause e)
  · left
    rw [S.variableValue_eq,S.zero_port_true M a ha e hz]
    simp
  · right
    rw [S.clauseValue_eq]
    exact decide_eq_true hz

#print axioms variableValue_eq
#print axioms variableTemplate_directions
#print axioms zero_port_occupied
#print axioms clauseValue_eq
#print axioms clauseTemplate_directions
#print axioms connector_compatible

end CPGBookOccurrenceLayout.Input
