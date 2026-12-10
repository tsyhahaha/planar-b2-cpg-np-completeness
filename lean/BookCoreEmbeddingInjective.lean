import BookCoreEmbedding

/-! No two distinct vertices of the original normalized SAT graph map to
the same actual path label, including endpoint/internal connector cases
and genuine unused clause ports. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoreVertexRelabel

variable {nv nc no : Nat}

def corePathKind : CorePathIndex nc no → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem connector_kind_zero (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (r : Fin (no*3) × Fin 7) : corePathKind (S.connectorCoreLabel M a ha r) = 0 ↔ r.2.val = 0 := by
  unfold connectorCoreLabel
  split_ifs <;> simp_all [corePathKind,variableEndLabel,clauseEndLabel,clausePortLabel]

theorem connector_kind_one (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (r : Fin (no*3) × Fin 7) : corePathKind (S.connectorCoreLabel M a ha r) = 1 ↔ r.2.val = 6 := by
  unfold connectorCoreLabel
  split_ifs <;> simp_all [corePathKind,variableEndLabel,clauseEndLabel,clausePortLabel]

theorem connectorCoreLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.connectorCoreLabel M a ha) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  have hk := congrArg corePathKind he
  have hz : i.val = 0 ↔ j.val = 0 := by
    rw [←S.connector_kind_zero M a ha (r,i),←S.connector_kind_zero M a ha (s,j),hk]
  have hsix : i.val = 6 ↔ j.val = 6 := by
    rw [←S.connector_kind_one M a ha (r,i),←S.connector_kind_one M a ha (s,j),hk]
  by_cases hi0 : i.val = 0
  · have hj0 := hz.mp hi0
    have hh : S.variableEndLabel M a (Incidence.index.symm r) =
        S.variableEndLabel M a (Incidence.index.symm s) := by
      simpa only [connectorCoreLabel,dif_pos hi0,dif_pos hj0] using he
    exact Prod.ext (Incidence.index.symm.injective (S.variableEndLabel_injective M a hh))
      (Fin.ext (hi0.trans hj0.symm))
  · have hj0 : j.val ≠ 0 := fun h => hi0 (hz.mpr h)
    by_cases hi6 : i.val = 6
    · have hj6 := hsix.mp hi6
      have hh : S.clauseEndLabel M a ha (Incidence.index.symm r) =
          S.clauseEndLabel M a ha (Incidence.index.symm s) := by
        simpa only [connectorCoreLabel,dif_neg hi0,dif_neg hj0,dif_pos hi6,dif_pos hj6] using he
      exact Prod.ext (Incidence.index.symm.injective (S.clauseEndLabel_injective M a ha hh))
        (Fin.ext (hi6.trans hj6.symm))
    · have hj6 : j.val ≠ 6 := fun h => hi6 (hsix.mpr h)
      simp only [connectorCoreLabel,dif_neg hi0,dif_neg hj0,dif_neg hi6,dif_neg hj6] at he
      have hp := Sum.inr.inj (Sum.inr.inj he)
      have hr : r = s := Incidence.index.symm.injective (congrArg Prod.fst hp)
      subst s
      have hv := congrArg Prod.snd hp
      exact Prod.ext rfl (internalIndex_injective _ i j (by have := i.isLt; omega)
        (by have := j.isLt; omega) hv)

theorem variableCore_ne_end (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (v : Fin no × Fin 5) (e : Incidence no) : S.variableCoreLabel M a v ≠ S.variableEndLabel M a e := by
  intro he
  have hp := Sum.inl.inj he
  have hw := congrArg Prod.snd hp
  have hv := congrArg Fin.val hw
  change (wheelIndex (S.variableTemplate M a v.1).portMap v.2).val =
    5+(S.variableStubSlot M a e).val at hv
  have hl := wheelIndex_lt (S.variableTemplate M a v.1).portMap v.2
  omega

theorem clauseCore_ne_port (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (p : (Fin nc ⊕ Fin no) × Fin 3) :
    S.clauseCoreLabel M a ha c ≠ S.clausePortLabel M a ha p := by
  intro he
  have hp := Sum.inl.inj (Sum.inr.inj he)
  have hw := congrArg Prod.snd hp
  have hv := congrArg Fin.val hw
  change (clauseIndex (S.clauseTemplate M a ha (finSumFinEquiv.symm c.1)).matching c.2).val =
    7+(CPGCoreTemplateCoverage.permutation (S.clauseTemplate M a ha p.1).matching p.2).val at hv
  have hl := clauseIndex_lt (S.clauseTemplate M a ha (finSumFinEquiv.symm c.1)).matching c.2
  omega

theorem clauseEnd_ne_dummy (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (d : (S.normalized M).Dummy) :
    S.clauseEndLabel M a ha e ≠ S.dummyCoreLabel M a ha d := by
  intro he
  have hp := S.clausePortLabel_injective M a ha he
  have hc : S.incidenceClause e = finSumFinEquiv.symm d.val.1 := congrArg Prod.fst hp
  have hj : S.incidenceClausePort e = d.val.2 := congrArg Prod.snd hp
  apply d.property (Incidence.index e)
  apply Prod.ext
  · change (S.normalized M).clause (Incidence.index e) = d.val.1
    rw [S.incidence_clause_matches,hc,Equiv.apply_symm_apply]
  · change (S.normalized M).clausePort (Incidence.index e) = d.val.2
    rw [S.incidence_clause_port_matches,hj]

theorem variableCore_ne_clause (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no × Fin 5) (c : Fin (nc+no) × Fin 7) :
    S.variableCoreLabel M a v ≠ S.clauseCoreLabel M a ha c := by
  simp [variableCoreLabel,clauseCoreLabel]

theorem variableCore_ne_connector (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no × Fin 5) (r : Fin (no*3) × Fin 7) :
    S.variableCoreLabel M a v ≠ S.connectorCoreLabel M a ha r := by
  intro he
  unfold connectorCoreLabel at he
  split_ifs at he
  · exact S.variableCore_ne_end M a v _ he
  · simp [variableCoreLabel,clauseEndLabel,clausePortLabel] at he
  · simp [variableCoreLabel] at he

theorem variableCore_ne_dummy (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no × Fin 5) (d : (S.normalized M).Dummy) :
    S.variableCoreLabel M a v ≠ S.dummyCoreLabel M a ha d := by
  simp [variableCoreLabel,dummyCoreLabel,clausePortLabel]

theorem clauseCore_ne_connector (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (r : Fin (no*3) × Fin 7) :
    S.clauseCoreLabel M a ha c ≠ S.connectorCoreLabel M a ha r := by
  intro he
  unfold connectorCoreLabel at he
  split_ifs at he
  · simp [clauseCoreLabel,variableEndLabel] at he
  · exact S.clauseCore_ne_port M a ha c _ he
  · simp [clauseCoreLabel] at he

theorem clauseCore_ne_dummy (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) (d : (S.normalized M).Dummy) :
    S.clauseCoreLabel M a ha c ≠ S.dummyCoreLabel M a ha d :=
  S.clauseCore_ne_port M a ha c _

theorem connectorCore_ne_dummy (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (r : Fin (no*3) × Fin 7) (d : (S.normalized M).Dummy) :
    S.connectorCoreLabel M a ha r ≠ S.dummyCoreLabel M a ha d := by
  intro he
  unfold connectorCoreLabel at he
  split_ifs at he
  · simp [variableEndLabel,dummyCoreLabel,clausePortLabel] at he
  · exact S.clauseEnd_ne_dummy M a ha _ d he
  · simp [dummyCoreLabel,clausePortLabel] at he

theorem coreEmbedding_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.coreEmbedding M a ha) := by
  intro x y he
  rcases x with v|c|r|d <;> rcases y with u|b|s|f
  · exact congrArg Sum.inl (S.variableCoreLabel_injective M a he)
  · exact False.elim (S.variableCore_ne_clause M a ha v b he)
  · exact False.elim (S.variableCore_ne_connector M a ha v s he)
  · exact False.elim (S.variableCore_ne_dummy M a ha v f he)
  · exact False.elim (S.variableCore_ne_clause M a ha u c he.symm)
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (S.clauseCoreLabel_injective M a ha he)
  · exact False.elim (S.clauseCore_ne_connector M a ha c s he)
  · exact False.elim (S.clauseCore_ne_dummy M a ha c f he)
  · exact False.elim (S.variableCore_ne_connector M a ha u r he.symm)
  · exact False.elim (S.clauseCore_ne_connector M a ha b r he.symm)
  · exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inl z))) (S.connectorCoreLabel_injective M a ha he)
  · exact False.elim (S.connectorCore_ne_dummy M a ha r f he)
  · exact False.elim (S.variableCore_ne_dummy M a ha u d he.symm)
  · exact False.elim (S.clauseCore_ne_dummy M a ha b d he.symm)
  · exact False.elim (S.connectorCore_ne_dummy M a ha s d he.symm)
  · exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inr z))) (S.dummyCoreLabel_injective M a ha he)

#print axioms connectorCoreLabel_injective
#print axioms variableCore_ne_end
#print axioms clauseCore_ne_port
#print axioms clauseEnd_ne_dummy
#print axioms coreEmbedding_injective

end CPGBookOccurrenceLayout.Input
