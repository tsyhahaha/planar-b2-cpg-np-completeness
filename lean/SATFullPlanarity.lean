import FiniteAttachmentFamily
import SATCoreIncidence
import GadgetEdgeListShape
import AttachedCoreSoundness

/-! All actual F52 attachments preserve planarity of the original SAT graph.
The exact core graph must still be proved planar independently; this theorem
does not assume satisfiability and does not assert the missing core premise. -/

set_option autoImplicit false

namespace CPGSATCore.Instance
open Complexity CPGAttachmentFamilyPlanarity CPGAttachmentFamilyShape
open CPGFiniteAttachmentFamily CPGPlanarGraphRelabel CPGGadgetEdgeListShape

variable {nv nc no : Nat} (I : Instance nv nc no)

noncomputable def attachmentList : List I.Attachment := Finset.univ.toList

theorem attachmentList_nodup : I.attachmentList.Nodup := Finset.nodup_toList _

theorem attachmentList_all (a : I.Attachment) : a ∈ I.attachmentList := by
  simp [attachmentList]

noncomputable def planarFullEdges (es : List (I.Vertex × I.Vertex)) : List (I.FullVertex × I.FullVertex) :=
  finiteEdges es (fun a : I.Attachment => a.val) I.attachmentList

theorem planarFullEdges_shape (es : List (I.Vertex × I.Vertex)) (hs : Realizes es I.adj) :
    Realizes (I.planarFullEdges es) I.fullAdj := by
  intro x y
  change Edge (finiteEdges es (fun a : I.Attachment => a.val) I.attachmentList) x y ↔ _
  rw [finiteEdges_shape]
  rcases x with x|⟨s,a⟩ <;> rcases y with y|⟨t,b⟩
  · change Edge (familyEdges es (fun a : I.Attachment => a.val) I.attachmentList) (.inl x) (.inl y) ↔ _
    rw [family_core_core]
    exact hs x y
  · change Edge (familyEdges es (fun a : I.Attachment => a.val) I.attachmentList) (.inl x) (.inr (t,b.val)) ↔ _
    rw [family_core_gadget]
    change (t ∈ I.attachmentList ∧ x = t.val ∧ b.val = 0) ↔
      decide (x = t.val ∧ b = CPGGadget.root 0) = true
    rw [show CPGGadget.root 0 = (0 : Fin 52) from rfl]
    constructor
    · rintro ⟨_,hx,hb⟩
      exact decide_eq_true ⟨hx,Fin.ext hb⟩
    · intro h
      obtain ⟨hx,hb⟩ := of_decide_eq_true h
      exact ⟨I.attachmentList_all t,hx,congrArg Fin.val hb⟩
  · change Edge (familyEdges es (fun a : I.Attachment => a.val) I.attachmentList) (.inr (s,a.val)) (.inl y) ↔ _
    rw [edge_symm,family_core_gadget]
    change (s ∈ I.attachmentList ∧ y = s.val ∧ a.val = 0) ↔
      decide (y = s.val ∧ a = CPGGadget.root 0) = true
    rw [show CPGGadget.root 0 = (0 : Fin 52) from rfl]
    constructor
    · rintro ⟨_,hy,ha⟩
      exact decide_eq_true ⟨hy,Fin.ext ha⟩
    · intro h
      obtain ⟨hy,ha⟩ := of_decide_eq_true h
      exact ⟨I.attachmentList_all s,hy,congrArg Fin.val ha⟩
  · change Edge (familyEdges es (fun a : I.Attachment => a.val) I.attachmentList) (.inr (s,a.val)) (.inr (t,b.val)) ↔ _
    rw [family_gadget_gadget,gadget_edge_iff]
    by_cases h : s = t
    · subst t
      simp [I.attachmentList_all,fullAdj]
    · have hv : s.val ≠ t.val := fun he => h (Subtype.ext he)
      simp [h,hv,fullAdj]

theorem planarFullEdges_planar (es : List (I.Vertex × I.Vertex)) (hs : Realizes es I.adj)
    (hp : PlanarGraph es) : PlanarGraph (I.planarFullEdges es) := by
  apply planar_finite_family es (fun a : I.Attachment => a.val) I.attachmentList I.attachmentList_nodup
  · intro a _
    exact I.core_incident es hs a.val
  · exact hp

theorem full_planar_of_core
    (hcore : ∃ es : List (I.Vertex × I.Vertex), Realizes es I.adj ∧ PlanarGraph es) :
    ∃ es : List (I.FullVertex × I.FullVertex), Realizes es I.fullAdj ∧ PlanarGraph es := by
  obtain ⟨es,hs,hp⟩ := hcore
  exact ⟨I.planarFullEdges es,I.planarFullEdges_shape es hs,I.planarFullEdges_planar es hs hp⟩

#print axioms attachmentList_nodup
#print axioms planarFullEdges_shape
#print axioms planarFullEdges_planar
#print axioms full_planar_of_core

end CPGSATCore.Instance
