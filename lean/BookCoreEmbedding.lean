import CoreVertexRelabel

/-! Map the vertices of the exact normalized SAT graph to actual path labels.
This is an assignment-dependent witness map, not the reduction graph itself.
The source graph is unchanged. Port-label injectivity follows from the actual
occurrence slots and selected matching permutations. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoreVertexRelabel CPGCoreTemplateCoverage

variable {nv nc no : Nat}

def variableCoreLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (v : Fin no × Fin 5) : CorePathIndex nc no :=
  .inl (v.1,wheelIndex (S.variableTemplate M a v.1).portMap v.2)

def clauseCoreLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin (nc+no) × Fin 7) : CorePathIndex nc no :=
  .inr (.inl (finSumFinEquiv.symm c.1,
    clauseIndex (S.clauseTemplate M a ha (finSumFinEquiv.symm c.1)).matching c.2))

def variablePortPathIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (e : Incidence no) : Fin 8 :=
  ⟨5+(S.variableStubSlot M a e).val,by have := (S.variableStubSlot M a e).isLt; omega⟩

def variableEndLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (e : Incidence no) : CorePathIndex nc no :=
  .inl (S.incidenceVariable M e,S.variablePortPathIndex M a e)

def clausePortLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : (Fin nc ⊕ Fin no) × Fin 3) : CorePathIndex nc no :=
  .inr (.inl (c.1,S.clausePortPathIndex M a ha c.1 c.2))

def clauseEndLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) : CorePathIndex nc no :=
  S.clausePortLabel M a ha (S.incidenceClause e,S.incidenceClausePort e)

def connectorCoreLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (r : Fin (no*3) × Fin 7) : CorePathIndex nc no :=
  if h0 : r.2.val = 0 then S.variableEndLabel M a (Incidence.index.symm r.1)
  else if h6 : r.2.val = 6 then S.clauseEndLabel M a ha (Incidence.index.symm r.1)
  else .inr (.inr (Incidence.index.symm r.1,
    internalIndex (S.connectorReverse M a (Incidence.index.symm r.1)) r.2 (by have := r.2.isLt; omega)))

def dummyCoreLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (d : (S.normalized M).Dummy) : CorePathIndex nc no :=
  S.clausePortLabel M a ha (finSumFinEquiv.symm d.val.1,d.val.2)

def coreEmbedding (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    (S.normalized M).Vertex → CorePathIndex nc no
  | .inl v => S.variableCoreLabel M a v
  | .inr (.inl c) => S.clauseCoreLabel M a ha c
  | .inr (.inr (.inl r)) => S.connectorCoreLabel M a ha r
  | .inr (.inr (.inr d)) => S.dummyCoreLabel M a ha d

theorem variableCoreLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool) :
    Function.Injective (S.variableCoreLabel M a) := by
  rintro ⟨v,w⟩ ⟨u,z⟩ he
  have hp := Sum.inl.inj he
  have hv : v = u := congrArg Prod.fst hp
  subst u
  have hw := wheelIndex_injective (S.variableTemplate M a v).portMap (congrArg Prod.snd hp)
  exact Prod.ext rfl hw

theorem clauseCoreLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.clauseCoreLabel M a ha) := by
  rintro ⟨c,w⟩ ⟨d,z⟩ he
  have hp := Sum.inl.inj (Sum.inr.inj he)
  have hc : c = d := finSumFinEquiv.symm.injective (congrArg Prod.fst hp)
  subst d
  have hw := clauseIndex_injective (S.clauseTemplate M a ha (finSumFinEquiv.symm c)).matching
    (congrArg Prod.snd hp)
  exact Prod.ext rfl hw

theorem variableEndLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool) :
    Function.Injective (S.variableEndLabel M a) := by
  intro e f he
  have hp := Sum.inl.inj he
  have hv : S.incidenceVariable M e = S.incidenceVariable M f := congrArg Prod.fst hp
  have hw := congrArg Prod.snd hp
  have hwval := congrArg Fin.val hw
  change 5+(S.variableStubSlot M a e).val = 5+(S.variableStubSlot M a f).val at hwval
  have hs : S.variableStubSlot M a e = S.variableStubSlot M a f := Fin.ext (by omega)
  simp only [variableStubSlot,←hv] at hs
  have hk := matching_injective (S.variableTemplate M a (S.incidenceVariable M e)).matching hs
  calc
    e = S.atVariable M (S.incidenceVariable M e) (variableIndex e) := (S.atVariable_index M e).symm
    _ = S.atVariable M (S.incidenceVariable M f) (variableIndex f) := by rw [hv,hk]
    _ = f := S.atVariable_index M f

theorem clausePortPathIndex_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (c : Fin nc ⊕ Fin no) :
    Function.Injective (S.clausePortPathIndex M a ha c) := by
  intro j k he
  have hv := congrArg Fin.val he
  change 7+(permutation (S.clauseTemplate M a ha c).matching j).val =
    7+(permutation (S.clauseTemplate M a ha c).matching k).val at hv
  exact matching_injective (S.clauseTemplate M a ha c).matching (Fin.ext (by omega))

theorem clausePortLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.clausePortLabel M a ha) := by
  rintro ⟨c,j⟩ ⟨d,k⟩ he
  have hp := Sum.inl.inj (Sum.inr.inj he)
  have hc : c = d := congrArg Prod.fst hp
  subst d
  exact Prod.ext rfl (S.clausePortPathIndex_injective M a ha c (congrArg Prod.snd hp))

theorem clauseEndLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.clauseEndLabel M a ha) := by
  intro e f he
  have hp := S.clausePortLabel_injective M a ha he
  have hc : S.incidenceClause e = S.incidenceClause f := congrArg Prod.fst hp
  have hj : S.incidenceClausePort e = S.incidenceClausePort f := congrArg Prod.snd hp
  apply Incidence.index.injective
  apply (S.normalized M).clause_slots
  apply Prod.ext
  · change (S.normalized M).clause (Incidence.index e) = (S.normalized M).clause (Incidence.index f)
    rw [S.incidence_clause_matches,S.incidence_clause_matches,hc]
  · change (S.normalized M).clausePort (Incidence.index e) = (S.normalized M).clausePort (Incidence.index f)
    rw [S.incidence_clause_port_matches,S.incidence_clause_port_matches,hj]

theorem dummyCoreLabel_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.dummyCoreLabel M a ha) := by
  intro d f he
  have hp := S.clausePortLabel_injective M a ha he
  have hc := congrArg Prod.fst hp
  have hj := congrArg Prod.snd hp
  apply Subtype.ext
  exact Prod.ext (finSumFinEquiv.symm.injective hc) hj

#print axioms variableCoreLabel_injective
#print axioms clauseCoreLabel_injective
#print axioms variableEndLabel_injective
#print axioms clausePortLabel_injective
#print axioms clauseEndLabel_injective
#print axioms dummyCoreLabel_injective

end CPGBookOccurrenceLayout.Input
