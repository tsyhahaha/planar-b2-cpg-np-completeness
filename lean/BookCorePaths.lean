import BookLocalSeparation

/-! One indexed family containing every actual local path and all five
internal paths of each incidence. Attachment freedom quantifies over this
entire family; its identification with the SAT graph remains separate. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout

abbrev CorePathIndex (nc no : Nat) :=
  (Fin no × Fin 8) ⊕ (((Fin nc ⊕ Fin no) × Fin 10) ⊕ (Incidence no × Fin 5))

namespace Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGPlacedTemplateWindows CPGCoreTemplatePorts
open CPGCorePortGeometry CPGConnectorChain CPGScaledFreeWindow

variable {nv nc no : Nat}

def corePath (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    CorePathIndex nc no → Path
  | .inl (v,w) => S.variableLocalPath M a v w
  | .inr (.inl (c,w)) => S.clauseLocalPath M a ha c w
  | .inr (.inr (e,k)) => (S.connectorChain M a ha e).path k

theorem corePath_checked (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) : pathCheck (S.corePath M a ha x) = true := by
  rcases x with ⟨v,w⟩|⟨c,w⟩|⟨e,k⟩
  · exact S.variableLocalPath_checked M a v w
  · exact S.clauseLocalPath_checked M a ha c w
  · exact (S.connectorChain_valid hm hlevels a ha e).checked k

theorem corePath_short (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) : (S.corePath M a ha x).length ≤ 3 := by
  rcases x with ⟨v,w⟩|⟨c,w⟩|⟨e,k⟩
  · exact S.variableLocalPath_short M a v w
  · exact S.clauseLocalPath_short M a ha c w
  · exact Nat.le_of_eq ((S.connectorChain M a ha e).short k)

theorem corePath_shortEnd (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) :
    ShortEnd (S.corePath M a ha x)
      ((S.corePath M a ha x).getD ((S.corePath M a ha x).length-2) (0,0))
      ((S.corePath M a ha x).getLastD (0,0)) :=
  checked_shortEnd _ (S.corePath_checked hm hlevels a ha x) (S.corePath_short M a ha x)

def CorePathFree (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) : Prop :=
  ∀ y : CorePathIndex nc no, y ≠ x →
    ¬Trace (S.corePath M a ha y) ((S.corePath M a ha x).getLastD (0,0))

theorem corePath_variable_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no) (w : Fin 8)
    (hf : lastFree (CPGCoreTemplateSymmetry.paths (S.variableTemplateIndex M a v)
      (S.variableTemplate M a v).spatial) w.val = true)
    (hn : ∀ e, v = S.incidenceVariable M e →
      w.val ≠ term (S.variableTemplateIndex M a v) (S.variableStubSlot M a e)) :
    S.CorePathFree M a ha (.inl (v,w)) := by
  have own := checked_last_trace _ (S.variableLocalPath_checked M a v w)
  intro y hne
  rcases y with ⟨u,z⟩|⟨c,z⟩|⟨e,k⟩
  · by_cases huv : u = v
    · subst u
      apply templatePath_last_free 10000 ((S.layout M).copyPoint v)
        (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial
        (S.variablePathIndex M a v w) (S.variablePathIndex M a v z) hf
      intro he
      exact hne (congrArg (fun t : Fin 8 => (Sum.inl (v,t) : CorePathIndex nc no)) (Fin.ext he))
    · intro ht
      exact S.variableLocalPaths_disjoint hm hlevels a v u (Ne.symm huv) w z _ ⟨own,ht⟩
  · intro ht
    exact S.variable_clauseLocalPaths_disjoint hm hlevels a ha v c w z _ ⟨own,ht⟩
  · intro ht
    exact S.connector_variable_nonport_disjoint hm hlevels a ha e k v w (hn e) _ ⟨ht,own⟩

theorem corePath_clause_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10)
    (hf : lastFree (CPGCoreTemplateSymmetry.paths (S.clauseTemplateIndex M a ha c)
      (S.clauseTemplate M a ha c).spatial) w.val = true)
    (hn : ∀ e, c = S.incidenceClause e →
      w.val ≠ term (S.clauseTemplateIndex M a ha c) (S.clauseStubSlot M a ha e)) :
    S.CorePathFree M a ha (.inr (.inl (c,w))) := by
  have own := checked_last_trace _ (S.clauseLocalPath_checked M a ha c w)
  intro y hne
  rcases y with ⟨v,z⟩|⟨d,z⟩|⟨e,k⟩
  · intro ht
    exact S.variable_clauseLocalPaths_disjoint hm hlevels a ha v c z w _ ⟨ht,own⟩
  · by_cases hdc : d = c
    · subst d
      apply templatePath_last_free 10000 (S.clauseLocation M c)
        (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial
        (S.clausePathIndex M a ha c w) (S.clausePathIndex M a ha c z) hf
      intro he
      exact hne (congrArg (fun t : Fin 10 => (Sum.inr (Sum.inl (c,t)) : CorePathIndex nc no)) (Fin.ext he))
    · intro ht
      exact S.clauseLocalPaths_disjoint hm hlevels a ha c d (Ne.symm hdc) w z _ ⟨own,ht⟩
  · intro ht
    exact S.connector_clause_nonport_disjoint hm hlevels a ha e k c w (hn e) _ ⟨ht,own⟩

theorem corePath_connector_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) : S.CorePathFree M a ha (.inr (.inr (e,k))) := by
  intro y hne
  rcases y with ⟨v,z⟩|⟨c,z⟩|⟨f,l⟩
  · exact S.connector_tail_free_variables hm hlevels a ha e k v z
  · exact S.connector_tail_free_clauses hm hlevels a ha e k c z
  · apply S.connector_tail_free_among_chains hm hlevels a ha e f k l
    by_contra hh
    simp only [not_or,not_not] at hh
    exact hne (by rw [hh.1,hh.2])

theorem corePath_rim_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no) (w : Fin 4) :
    S.CorePathFree M a ha (.inl (v,⟨w.val,by omega⟩)) := by
  apply S.corePath_variable_free hm hlevels a ha
  · exact listed_lastFree _ _ _ (variable_rim_listed (S.variableTemplate M a v).template w)
  · intro e he hh
    change w.val = (if (S.variableTemplate M a v).template.val < 4 then 5 else 7) +
      (S.variableStubSlot M a e).val at hh
    rw [if_pos (S.variableTemplate M a v).template.isLt] at hh
    omega

theorem corePath_clause_core_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 6) :
    S.CorePathFree M a ha (.inr (.inl (c,⟨w.val,by omega⟩))) := by
  apply S.corePath_clause_free hm hlevels a ha
  · exact listed_lastFree _ _ _ (clause_core_listed (S.clauseTemplate M a ha c).template w)
  · intro e he hh
    change w.val = (if (S.clauseTemplate M a ha c).template.val+4 < 4 then 5 else 7) +
      (S.clauseStubSlot M a ha e).val at hh
    rw [if_neg (by omega : ¬(S.clauseTemplate M a ha c).template.val+4 < 4)] at hh
    omega

#print axioms corePath_checked
#print axioms corePath_shortEnd
#print axioms corePath_variable_free
#print axioms corePath_clause_free
#print axioms corePath_connector_free
#print axioms corePath_rim_free
#print axioms corePath_clause_core_free

end Input
end CPGBookOccurrenceLayout
