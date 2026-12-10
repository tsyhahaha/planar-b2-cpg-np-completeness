import WindowTemplateContacts
import BookConnectorPortStubs

/-! The actual selected, translated local paths, with fixed eight-vertex
variable and ten-vertex clause indices. These will form the local blocks of
the full core certificate. -/

set_option autoImplicit false

namespace CPGCoreTemplateSymmetry

theorem variable_length : ∀ i : Fin 4, ∀ s : Fin 8,
    (paths ⟨i.val,by omega⟩ s).length = 8 := by decide

theorem clause_length : ∀ i : Fin 2, ∀ s : Fin 8,
    (paths ⟨i.val+4,by omega⟩ s).length = 10 := by decide

end CPGCoreTemplateSymmetry

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGPlacedTemplateWindows CPGVariableCyclePaths CPGIntegerRouteClearance CPGConnectorChain

variable {nv nc no : Nat}

def variableTemplateIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) : Fin 6 :=
  ⟨(S.variableTemplate M a v).template.val,by omega⟩

def clauseTemplateIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) : Fin 6 := ⟨(S.clauseTemplate M a ha c).template.val+4,by omega⟩

theorem variableTemplate_length (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) :
    (CPGCoreTemplateSymmetry.paths (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial).length = 8 :=
  CPGCoreTemplateSymmetry.variable_length _ _

theorem clauseTemplate_length (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) :
    (CPGCoreTemplateSymmetry.paths (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial).length = 10 :=
  CPGCoreTemplateSymmetry.clause_length _ _

def variablePathIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) (w : Fin 8) :
    Fin (CPGCoreTemplateSymmetry.paths (S.variableTemplateIndex M a v) (S.variableTemplate M a v).spatial).length :=
  ⟨w.val,by rw [S.variableTemplate_length]; exact w.isLt⟩

def clausePathIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10) :
    Fin (CPGCoreTemplateSymmetry.paths (S.clauseTemplateIndex M a ha c) (S.clauseTemplate M a ha c).spatial).length :=
  ⟨w.val,by rw [S.clauseTemplate_length]; exact w.isLt⟩

def variableLocalPath (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) (w : Fin 8) : Path :=
  templatePath 10000 ((S.layout M).copyPoint v) (S.variableTemplateIndex M a v)
    (S.variableTemplate M a v).spatial w.val

def clauseLocalPath (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10) : Path :=
  templatePath 10000 (S.clauseLocation M c) (S.clauseTemplateIndex M a ha c)
    (S.clauseTemplate M a ha c).spatial w.val

theorem variableLocalPath_checked (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) (w : Fin 8) :
    pathCheck (S.variableLocalPath M a v w) = true :=
  templatePath_checked _ _ _ _ (S.variablePathIndex M a v w)

theorem clauseLocalPath_checked (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10) : pathCheck (S.clauseLocalPath M a ha c w) = true :=
  templatePath_checked _ _ _ _ (S.clausePathIndex M a ha c w)

theorem variableLocalPath_short (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no) (w : Fin 8) :
    (S.variableLocalPath M a v w).length ≤ 3 := by
  simp only [variableLocalPath,templatePath,placedPath,Frame.path,List.length_map]
  exact CPGCoreTemplateSymmetry.all_short _ _ _ (getD_mem_paths _ (S.variablePathIndex M a v w))

theorem clauseLocalPath_short (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10) : (S.clauseLocalPath M a ha c w).length ≤ 3 := by
  simp only [clauseLocalPath,templatePath,placedPath,Frame.path,List.length_map]
  exact CPGCoreTemplateSymmetry.all_short _ _ _ (getD_mem_paths _ (S.clausePathIndex M a ha c w))

theorem variableLocalPath_near (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (v : Fin no)
    (w : Fin 8) (q : Int × Int) (hq : Trace (S.variableLocalPath M a v w) q) :
    NearPoint 10000 20 ((S.layout M).copyPoint v) q :=
  templatePath_near _ _ _ _ (S.variablePathIndex M a v w) q hq

theorem clauseLocalPath_near (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (c : Fin nc ⊕ Fin no) (w : Fin 10) (q : Int × Int) (hq : Trace (S.clauseLocalPath M a ha c w) q) :
    NearPoint 10000 20 (S.clauseLocation M c) q :=
  templatePath_near _ _ _ _ (S.clausePathIndex M a ha c w) q hq

#print axioms variableLocalPath_checked
#print axioms clauseLocalPath_checked
#print axioms variableLocalPath_short
#print axioms clauseLocalPath_short
#print axioms variableLocalPath_near
#print axioms clauseLocalPath_near

end CPGBookOccurrenceLayout.Input
