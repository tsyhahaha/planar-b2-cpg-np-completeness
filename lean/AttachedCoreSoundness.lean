import SATCoreSoundness
import GadgetAttachment
import Mathlib.Data.Fintype.EquivFin

/-! The actual augmented graph: a fresh F52 is attached by one bridge to every
specified core vertex. Any CPG representation of this graph implies source
satisfiability. No bend bound, free-endpoint premise or separate gadget premise
is assumed in the final reverse theorem. Forward geometry and complexity remain. -/

set_option autoImplicit false

namespace CPGSATCore.Instance

variable {nv nc no : Nat} (I : Instance nv nc no)

abbrev Attachment := {x : I.Vertex // I.needsFree x = true}
abbrev FullVertex := I.Vertex ⊕ (I.Attachment × Fin 52)

instance : Fintype I.FullVertex := by unfold FullVertex Attachment; infer_instance

def fullAdj : I.FullVertex → I.FullVertex → Bool
  | .inl x, .inl y => I.adj x y
  | .inr (s,a), .inr (t,b) => if s.val = t.val then CPGGadget.adj a b else false
  | .inl x, .inr (s,a) => decide (x = s.val ∧ a = CPGGadget.root 0)
  | .inr (s,a), .inl x => decide (x = s.val ∧ a = CPGGadget.root 0)

end CPGSATCore.Instance

namespace CPGSATCore

open CPGPolyline

structure FullDrawing {nv nc no : Nat} (I : Instance nv nc no) where
  size : Nat
  representation : Representation size
  embed : I.FullVertex → Fin size
  injective : Function.Injective embed
  shape : ∀ x y, representation.adj (embed x) (embed y) = I.fullAdj x y

namespace FullDrawing

variable {nv nc no : Nat} {I : Instance nv nc no} (D : FullDrawing I)

def coreSet : Set (Fin D.size) := Set.range (fun x : I.Vertex => D.embed (.inl x))

theorem attached_core_endpoint (x : I.Attachment) : ∃ b,
    ∀ w, w ∈ D.coreSet → w ≠ D.embed (.inl x.val) →
      (D.representation.path (D.embed (.inl x.val))).endpoint b ∉
        (D.representation.path w).piece.trace := by
  let f : Fin 52 → Fin D.size := fun a => D.embed (.inr (x,a))
  have fi : Function.Injective f := by
    intro a b h
    have same := D.injective h
    simpa using same
  have induced : ∀ a b, D.representation.adj (f a) (f b) = CPGGadget.adj a b := by
    intro a b
    simpa [f,Instance.fullAdj] using D.shape (.inr (x,a)) (.inr (x,b))
  have outside : ∀ a, D.embed (.inl x.val) ≠ f a := by
    intro a h
    have same := D.injective h
    contradiction
  have bridge : D.representation.adj (D.embed (.inl x.val)) (f (CPGGadget.root 0)) = true := by
    simpa [f,Instance.fullAdj] using D.shape (.inl x.val) (.inr (x,CPGGadget.root 0))
  have no_extra : ∀ a, a ≠ CPGGadget.root 0 →
      D.representation.adj (D.embed (.inl x.val)) (f a) = false := by
    intro a ha
    simpa [f,Instance.fullAdj,ha] using D.shape (.inl x.val) (.inr (x,a))
  have root_outside : f (CPGGadget.root 0) ∉ D.coreSet := by
    rintro ⟨y,hy⟩
    have same := D.injective hy
    contradiction
  have root_no_extra : ∀ w, w ∈ D.coreSet → w ≠ D.embed (.inl x.val) →
      D.representation.adj (f (CPGGadget.root 0)) w = false := by
    rintro w ⟨y,hy⟩ hne
    have neq : y ≠ x.val := by
      intro h
      apply hne
      rw [← hy,h]
    rw [← hy]
    simpa [f,Instance.fullAdj,neq] using D.shape (.inr (x,CPGGadget.root 0)) (.inl y)
  exact CPGGadget.attachment_leaves_free_core_endpoint D.representation f fi induced
    (D.embed (.inl x.val)) outside bridge no_extra D.coreSet root_outside root_no_extra

noncomputable def coreIndex (_D : FullDrawing I) : I.Vertex ≃ Fin (Fintype.card I.Vertex) :=
  Fintype.equivFin _

noncomputable def coreMap (i : Fin (Fintype.card I.Vertex)) : Fin D.size :=
  D.embed (.inl (D.coreIndex.symm i))

theorem coreMap_injective : Function.Injective D.coreMap := by
  intro i j h
  have same := D.injective h
  apply D.coreIndex.symm.injective
  exact Sum.inl.inj same

noncomputable def coreRepresentation : Representation (Fintype.card I.Vertex) :=
  D.representation.restrict D.coreMap D.coreMap_injective

theorem core_path (x : I.Vertex) :
    D.coreRepresentation.path (D.coreIndex x) = D.representation.path (D.embed (.inl x)) := by
  simp [coreRepresentation,Representation.restrict,coreMap]

noncomputable def coreBlocked (x : I.Vertex) : Bool :=
  if h : I.needsFree x = true then Classical.choose (D.attached_core_endpoint ⟨x,h⟩) else false

noncomputable def extractCore : Drawing I where
  size := Fintype.card I.Vertex
  representation := D.coreRepresentation
  embed := D.coreIndex
  injective := D.coreIndex.injective
  shape := by
    intro x y
    simp only [coreRepresentation,Representation.restrict,coreMap,Equiv.symm_apply_apply]
    exact D.shape (.inl x) (.inl y)
  blocked := D.coreBlocked
  free := by
    intro x hx w hne
    have spec := Classical.choose_spec (D.attached_core_endpoint ⟨x,hx⟩)
    have hw : D.coreMap w ∈ D.coreSet := ⟨D.coreIndex.symm w,rfl⟩
    have different : D.coreMap w ≠ D.embed (.inl x) := by
      intro h
      have same := Sum.inl.inj (D.injective h)
      apply hne
      exact (D.coreIndex.apply_symm_apply w).symm.trans (congrArg D.coreIndex same)
    have unavailable := spec (D.coreMap w) hw different
    rw [D.core_path]
    simpa only [coreBlocked,dif_pos hx,coreRepresentation,Representation.restrict]
      using unavailable

include D in
theorem source_satisfiable : I.Satisfiable := D.extractCore.core_sound

theorem unsatisfiable_has_no_drawing (unsat : ¬I.Satisfiable) : ¬Nonempty (FullDrawing I) := by
  rintro ⟨D⟩
  exact unsat D.source_satisfiable

#print axioms attached_core_endpoint
#print axioms extractCore
#print axioms source_satisfiable
#print axioms unsatisfiable_has_no_drawing
#print source_satisfiable

end FullDrawing
end CPGSATCore
