import BookCoreSafety
import BookDummyFreedom
import Mathlib.Data.List.OfFn

/-! The full actual path list and its computed contact edges form a checked
drawing. This supplies the geometric fields needed by CoreCertificate, while
the injective correspondence and shape theorem for the original SAT vertices
are still explicit remaining obligations. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate

def contactEdges (ps : List Path) : List (Nat × Nat) :=
  ((List.range ps.length).product (List.range ps.length)).filter
    (fun ij => decide (ij.1 < ij.2) && contact (ps.getD ij.1 []) (ps.getD ij.2 []))

theorem contactEdges_contains (ps : List Path) (i j : Fin ps.length) (hij : i.val < j.val) :
    (contactEdges ps).contains (i.val,j.val) = contact (ps.getD i.val []) (ps.getD j.val []) := by
  apply Bool.eq_iff_iff.mpr
  simp [contactEdges,i.isLt,j.isLt,hij]

theorem contactEdges_checked (ps : List Path) (hp : ∀ p ∈ ps, pathCheck p = true)
    (hs : ∀ i j : Fin ps.length, i ≠ j → pairSafe (ps.getD i.val []) (ps.getD j.val []) = true) :
    drawingCheck ps (contactEdges ps) = true := by
  simp only [drawingCheck,Bool.and_eq_true,List.all_eq_true]
  refine ⟨hp,?_⟩
  intro i hi j hj
  by_cases hij : i < j
  · let u : Fin ps.length := ⟨i,List.mem_range.mp hi⟩
    let v : Fin ps.length := ⟨j,List.mem_range.mp hj⟩
    have hne : u ≠ v := by intro he; have h := congrArg Fin.val he; dsimp [u,v] at h; omega
    have he := contactEdges_contains ps u v hij
    simpa only [if_pos hij,Bool.and_eq_true,beq_iff_eq] using And.intro (hs u v hne) he.symm
  · simp only [if_neg hij]

theorem checked_contact_comm (p q : Path) (hp : pathCheck p = true) (hq : pathCheck q = true) :
    contact p q = contact q p := by
  apply Bool.eq_iff_iff.mpr
  rw [checked_contact_iff p q hp hq,checked_contact_iff q p hq hp]
  exact exists_congr (fun _ => and_comm)

theorem drawingAdj_contactEdges (ps : List Path) (hp : ∀ p ∈ ps, pathCheck p = true)
    (i j : Fin ps.length) :
    drawingAdj ps.length (contactEdges ps) i j =
      if i = j then false else contact (ps.getD i.val []) (ps.getD j.val []) := by
  by_cases he : i = j
  · simp [drawingAdj,he]
  · have hv : i.val ≠ j.val := fun hh => he (Fin.ext hh)
    rcases lt_or_gt_of_ne hv with hh|hh
    · simp only [drawingAdj,if_neg he,min_eq_left hh.le,max_eq_right hh.le]
      exact contactEdges_contains ps i j hh
    · simp only [drawingAdj,if_neg he,min_eq_right hh.le,max_eq_left hh.le]
      rw [contactEdges_contains ps j i hh]
      exact checked_contact_comm _ _ (hp _ (getD_mem_paths ps j)) (hp _ (getD_mem_paths ps i))

#print axioms contactEdges_checked
#print axioms drawingAdj_contactEdges

end CPGCoordinateCertificate

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGScaledFreeWindow

variable {nv nc no : Nat}

theorem corePathIndex_card : Fintype.card (CorePathIndex nc no) = 33*no+10*nc := by
  simp [CorePathIndex,Incidence,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def coreList (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a) : List Path :=
  List.ofFn (fun i : Fin (Fintype.card (CorePathIndex nc no)) =>
    S.corePath M a ha ((Fintype.equivFin (CorePathIndex nc no)).symm i))

theorem coreList_length (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    (S.coreList M a ha).length = 33*no+10*nc := by
  rw [coreList,List.length_ofFn,corePathIndex_card]

noncomputable def coreIndex (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) : Fin (S.coreList M a ha).length :=
  ⟨(Fintype.equivFin (CorePathIndex nc no) x).val,by
    simpa only [coreList,List.length_ofFn] using (Fintype.equivFin (CorePathIndex nc no) x).isLt⟩

theorem coreIndex_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    Function.Injective (S.coreIndex M a ha) := by
  intro x y he
  apply (Fintype.equivFin (CorePathIndex nc no)).injective
  have hv := congrArg Fin.val he
  exact Fin.ext hv

noncomputable def coreLabel (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (i : Fin (S.coreList M a ha).length) : CorePathIndex nc no :=
  (Fintype.equivFin (CorePathIndex nc no)).symm
    ⟨i.val,by simpa only [coreList,List.length_ofFn] using i.isLt⟩

theorem coreIndex_label (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (i : Fin (S.coreList M a ha).length) : S.coreIndex M a ha (S.coreLabel M a ha i) = i := by
  apply Fin.ext
  simp only [coreIndex,coreLabel,Equiv.apply_symm_apply]

theorem coreLabel_index (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) : S.coreLabel M a ha (S.coreIndex M a ha x) = x := by
  change (Fintype.equivFin (CorePathIndex nc no)).symm
    (Fintype.equivFin (CorePathIndex nc no) x) = x
  exact (Fintype.equivFin (CorePathIndex nc no)).symm_apply_apply x

theorem coreList_getD (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (i : Fin (S.coreList M a ha).length) :
    (S.coreList M a ha).getD i.val [] = S.corePath M a ha (S.coreLabel M a ha i) := by
  rw [List.getD_eq_getElem _ _ i.isLt]
  simp only [coreList,List.getElem_ofFn,coreLabel]

theorem coreList_getD_index (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) :
    (S.coreList M a ha).getD (S.coreIndex M a ha x).val [] = S.corePath M a ha x := by
  rw [S.coreList_getD,S.coreLabel_index]

theorem coreList_paths_checked (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    ∀ p ∈ S.coreList M a ha, pathCheck p = true := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact S.corePath_checked hm hlevels a ha _

theorem coreList_checked (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a) :
    drawingCheck (S.coreList M a ha) (contactEdges (S.coreList M a ha)) = true := by
  apply contactEdges_checked _ (S.coreList_paths_checked hm hlevels a ha)
  intro i j hne
  rw [S.coreList_getD,S.coreList_getD]
  apply S.corePath_pairSafe hm hlevels a ha
  intro he
  apply hne
  rw [←S.coreIndex_label M a ha i,←S.coreIndex_label M a ha j,he]

theorem coreList_shape_labels (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x y : CorePathIndex nc no) :
    drawingAdj (S.coreList M a ha).length (contactEdges (S.coreList M a ha))
      (S.coreIndex M a ha x) (S.coreIndex M a ha y) =
      if x = y then false else contact (S.corePath M a ha x) (S.corePath M a ha y) := by
  rw [drawingAdj_contactEdges _ (S.coreList_paths_checked hm hlevels a ha)]
  simp only [(S.coreIndex_injective M a ha).eq_iff,S.coreList_getD_index]

theorem coreList_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : CorePathIndex nc no) (hf : S.CorePathFree M a ha x)
    (i : Fin (S.coreList M a ha).length) (hne : i ≠ S.coreIndex M a ha x) :
    (S.corePath M a ha x).getLastD (0,0) ∉
      ((checkedRepresentation (S.coreList_checked hm hlevels a ha)).path i).piece.trace := by
  intro ht
  have htrace := ((drawingWitness (S.coreList_checked hm hlevels a ha) i).trace_iff _).mp ht
  change Trace ((S.coreList M a ha).getD i.val []) _ at htrace
  rw [S.coreList_getD] at htrace
  apply hf (S.coreLabel M a ha i) _ htrace
  intro he
  apply hne
  rw [←S.coreIndex_label M a ha i,he]

#print axioms corePathIndex_card
#print axioms coreList_length
#print axioms coreIndex_injective
#print axioms coreList_checked
#print axioms coreList_shape_labels
#print axioms coreList_free

end CPGBookOccurrenceLayout.Input
