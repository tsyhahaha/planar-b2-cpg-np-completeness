import BookPairSafetyTools

/-! Every pair of distinct paths in the complete actual core family passes
the Boolean contact-safety check. Both incident and nonincident cases are
included, with no assumption that the desired SAT graph has already been
identified. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGPlacedTemplateWindows CPGConnectorChain

variable {nv nc no : Nat}

theorem connector_variable_pairSafe_all (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (v : Fin no) (w : Fin 8) :
    pairSafe ((S.connectorChain M a ha e).path k) (S.variableLocalPath M a v w) = true := by
  by_cases hv : v = S.incidenceVariable M e
  · subst v
    exact (S.connector_variable_local_pair hm hlevels a ha e k w).1
  · exact pairSafe_of_disjoint _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
      (S.variableLocalPath_checked M a v w)
      (S.connector_variable_nonport_disjoint hm hlevels a ha e k v w (fun he => False.elim (hv he)))

theorem connector_clause_pairSafe_all (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (k : Fin 5) (c : Fin nc ⊕ Fin no) (w : Fin 10) :
    pairSafe ((S.connectorChain M a ha e).path k) (S.clauseLocalPath M a ha c w) = true := by
  by_cases hc : c = S.incidenceClause e
  · subst c
    exact (S.connector_clause_local_pair hm hlevels a ha e k w).1
  · exact pairSafe_of_disjoint _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
      (S.clauseLocalPath_checked M a ha c w)
      (S.connector_clause_nonport_disjoint hm hlevels a ha e k c w (fun he => False.elim (hc he)))

theorem corePath_pairSafe (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : CorePathIndex nc no) (hne : x ≠ y) :
    pairSafe (S.corePath M a ha x) (S.corePath M a ha y) = true := by
  rcases x with ⟨v,w⟩|⟨c,w⟩|⟨e,k⟩
  · rcases y with ⟨u,z⟩|⟨d,z⟩|⟨f,l⟩
    · by_cases hvu : v = u
      · subst u
        apply templatePath_pairSafe 10000 ((S.layout M).copyPoint v)
          (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial
          (S.variablePathIndex M a v w) (S.variablePathIndex M a v z)
        intro hh
        have hval := congrArg Fin.val hh
        have hwz : w = z := Fin.ext hval
        exact hne (by rw [hwz])
      · exact pairSafe_of_disjoint _ _ (S.variableLocalPath_checked M a v w)
          (S.variableLocalPath_checked M a u z) (S.variableLocalPaths_disjoint hm hlevels a v u hvu w z)
    · exact pairSafe_of_disjoint _ _ (S.variableLocalPath_checked M a v w)
        (S.clauseLocalPath_checked M a ha d z) (S.variable_clauseLocalPaths_disjoint hm hlevels a ha v d w z)
    · exact checked_pairSafe_reverse _ _ ((S.connectorChain_valid hm hlevels a ha f).checked l)
        (S.variableLocalPath_checked M a v w) (S.connector_variable_pairSafe_all hm hlevels a ha f l v w)
  · rcases y with ⟨u,z⟩|⟨d,z⟩|⟨f,l⟩
    · apply pairSafe_of_disjoint _ _ (S.clauseLocalPath_checked M a ha c w)
        (S.variableLocalPath_checked M a u z)
      exact fun q h => S.variable_clauseLocalPaths_disjoint hm hlevels a ha u c z w q h.symm
    · by_cases hcd : c = d
      · subst d
        apply templatePath_pairSafe 10000 (S.clauseLocation M c)
          (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial
          (S.clausePathIndex M a ha c w) (S.clausePathIndex M a ha c z)
        intro hh
        have hval := congrArg Fin.val hh
        have hwz : w = z := Fin.ext hval
        exact hne (by rw [hwz])
      · exact pairSafe_of_disjoint _ _ (S.clauseLocalPath_checked M a ha c w)
          (S.clauseLocalPath_checked M a ha d z) (S.clauseLocalPaths_disjoint hm hlevels a ha c d hcd w z)
    · exact checked_pairSafe_reverse _ _ ((S.connectorChain_valid hm hlevels a ha f).checked l)
        (S.clauseLocalPath_checked M a ha c w) (S.connector_clause_pairSafe_all hm hlevels a ha f l c w)
  · rcases y with ⟨u,z⟩|⟨d,z⟩|⟨f,l⟩
    · exact S.connector_variable_pairSafe_all hm hlevels a ha e k u z
    · exact S.connector_clause_pairSafe_all hm hlevels a ha e k d z
    · by_cases hef : e = f
      · subst f
        exact (S.connectorChain M a ha e).pairSafe_any (S.connectorChain_valid hm hlevels a ha e) k l
          (fun hkl => hne (by rw [hkl]))
      · exact pairSafe_of_disjoint _ _ ((S.connectorChain_valid hm hlevels a ha e).checked k)
          ((S.connectorChain_valid hm hlevels a ha f).checked l)
          (S.connectorChains_disjoint hm hlevels a ha e f hef k l)

#print axioms connector_variable_pairSafe_all
#print axioms connector_clause_pairSafe_all
#print axioms corePath_pairSafe

end CPGBookOccurrenceLayout.Input
