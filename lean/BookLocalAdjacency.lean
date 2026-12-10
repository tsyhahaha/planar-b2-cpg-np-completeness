import BookCoreEmbeddingInjective

/-! Exact adjacency of the actual indexed path family, with diagonal
contacts removed. Local blocks agree with their finite template graphs;
different nodes and different template types do not introduce edges. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate
open CPGVariableCyclePaths

theorem drawing_contact_eq {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v w : Fin ps.length) (hne : v ≠ w) :
    contact (ps.getD v.val []) (ps.getD w.val []) = drawingAdj ps.length es v w := by
  have hv : v.val ≠ w.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hh|hh
  · simp only [drawingAdj,if_neg hne,min_eq_left hh.le,max_eq_right hh.le]
    exact (drawing_pair h v w hh).2
  · simp only [drawingAdj,if_neg hne,min_eq_right hh.le,max_eq_left hh.le]
    rw [checked_contact_comm _ _ (drawing_path h v) (drawing_path h w)]
    exact (drawing_pair h w v hh).2

theorem contact_eq_false_of_disjoint (p q : Path) (hp : pathCheck p = true) (hq : pathCheck q = true)
    (hd : ∀ r, ¬(Trace p r ∧ Trace q r)) : contact p q = false := by
  apply Bool.eq_iff_iff.mpr
  rw [checked_contact_iff p q hp hq]
  simp only [Bool.false_eq_true,iff_false,not_exists]
  exact hd

end CPGCoordinateCertificate

namespace CPGPlacedTemplateWindows
open CPGCoordinateCertificate

theorem templatePath_contact_eq (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (j w : Fin (CPGCoreTemplateSymmetry.paths i s).length) (hne : j ≠ w) :
    contact (templatePath K v i s j.val) (templatePath K v i s w.val) =
      drawingAdj (CPGCoreTemplateSymmetry.paths i s).length (CPGLocalCoreTemplates.edges i) j w := by
  simp only [templatePath,placedPath_translation]
  rw [(translation K v).contact_map]
  exact drawing_contact_eq (CPGCoreTemplateSymmetry.all_valid i s) j w hne

end CPGPlacedTemplateWindows

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreVertexRelabel CPGVariableCyclePaths CPGPlacedTemplateWindows

variable {nv nc no : Nat}

def coreContact (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : CorePathIndex nc no) : Bool :=
  if x = y then false else contact (S.corePath M a ha x) (S.corePath M a ha y)

theorem coreContact_symmetric (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : CorePathIndex nc no) : S.coreContact M a ha x y = S.coreContact M a ha y x := by
  by_cases hxy : x = y
  · simp [coreContact,hxy]
  · simp only [coreContact,if_neg hxy,if_neg (Ne.symm hxy)]
    exact checked_contact_comm _ _ (S.corePath_checked hm hlevels a ha x) (S.corePath_checked hm hlevels a ha y)

theorem coreContact_of_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : CorePathIndex nc no) (hd : ∀ q, ¬(Trace (S.corePath M a ha x) q ∧ Trace (S.corePath M a ha y) q)) :
    S.coreContact M a ha x y = false := by
  have hc := contact_eq_false_of_disjoint _ _ (S.corePath_checked hm hlevels a ha x)
    (S.corePath_checked hm hlevels a ha y) hd
  simp only [coreContact,hc,ite_self]

theorem variableLocal_contact_eq (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (v : Fin no) (w z : Fin 8) (hne : w ≠ z) :
    contact (S.variableLocalPath M a v w) (S.variableLocalPath M a v z) =
      variableAdj (S.variableTemplate M a v).template w z := by
  have hn : S.variablePathIndex M a v w ≠ S.variablePathIndex M a v z := by
    intro he
    have hv := congrArg Fin.val he
    exact hne (Fin.ext hv)
  have h := templatePath_contact_eq 10000 ((S.layout M).copyPoint v) (S.variableTemplateIndex M a v)
    (S.variableTemplate M a v).spatial (S.variablePathIndex M a v w) (S.variablePathIndex M a v z) hn
  simpa only [variableLocalPath,variableAdj,variablePathIndex,variableTemplateIndex,drawingAdj,Fin.ext_iff] using h

theorem clauseLocal_contact_eq (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w z : Fin 10) (hne : w ≠ z) :
    contact (S.clauseLocalPath M a ha c w) (S.clauseLocalPath M a ha c z) =
      clauseAdj (S.clauseTemplate M a ha c).template w z := by
  have hn : S.clausePathIndex M a ha c w ≠ S.clausePathIndex M a ha c z := by
    intro he
    have hv := congrArg Fin.val he
    exact hne (Fin.ext hv)
  have h := templatePath_contact_eq 10000 (S.clauseLocation M c) (S.clauseTemplateIndex M a ha c)
    (S.clauseTemplate M a ha c).spatial (S.clausePathIndex M a ha c w) (S.clausePathIndex M a ha c z) hn
  simpa only [clauseLocalPath,clauseAdj,clausePathIndex,clauseTemplateIndex,drawingAdj,Fin.ext_iff] using h

theorem coreContact_variables (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v u : Fin no) (w z : Fin 8) :
    S.coreContact M a ha (.inl (v,w)) (.inl (u,z)) =
      (decide (v = u) && variableAdj (S.variableTemplate M a v).template w z) := by
  by_cases hv : v = u
  · subst u
    by_cases hw : w = z
    · subst z
      simp [coreContact,variableAdj,drawingAdj]
    · have hn : (Sum.inl (v,w) : CorePathIndex nc no) ≠ .inl (v,z) := by simp [hw]
      simp only [coreContact,if_neg hn,corePath,decide_true,Bool.true_and]
      exact S.variableLocal_contact_eq M a v w z hw
  · have hd := S.coreContact_of_disjoint hm hlevels a ha (.inl (v,w)) (.inl (u,z))
      (S.variableLocalPaths_disjoint hm hlevels a v u hv w z)
    simpa only [hv,decide_false,Bool.false_and] using hd

theorem coreContact_variable_clause (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (v : Fin no) (c : Fin nc ⊕ Fin no) (w : Fin 8) (z : Fin 10) :
    S.coreContact M a ha (.inl (v,w)) (.inr (.inl (c,z))) = false :=
  S.coreContact_of_disjoint hm hlevels a ha _ _ (S.variable_clauseLocalPaths_disjoint hm hlevels a ha v c w z)

theorem coreContact_clauses (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c d : Fin nc ⊕ Fin no) (w z : Fin 10) :
    S.coreContact M a ha (.inr (.inl (c,w))) (.inr (.inl (d,z))) =
      (decide (c = d) && clauseAdj (S.clauseTemplate M a ha c).template w z) := by
  by_cases hc : c = d
  · subst d
    by_cases hw : w = z
    · subst z
      simp [coreContact,clauseAdj,drawingAdj]
    · have hn : (Sum.inr (Sum.inl (c,w)) : CorePathIndex nc no) ≠ .inr (.inl (c,z)) := by simp [hw]
      simp only [coreContact,if_neg hn,corePath,decide_true,Bool.true_and]
      exact S.clauseLocal_contact_eq M a ha c w z hw
  · have hd := S.coreContact_of_disjoint hm hlevels a ha (.inr (.inl (c,w))) (.inr (.inl (d,z)))
      (S.clauseLocalPaths_disjoint hm hlevels a ha c d hc w z)
    simpa only [hc,decide_false,Bool.false_and] using hd

#print axioms coreContact_symmetric
#print axioms variableLocal_contact_eq
#print axioms clauseLocal_contact_eq
#print axioms coreContact_variables
#print axioms coreContact_variable_clause
#print axioms coreContact_clauses

end CPGBookOccurrenceLayout.Input
