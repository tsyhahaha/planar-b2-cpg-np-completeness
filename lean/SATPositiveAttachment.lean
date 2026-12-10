import AllAttachments
import AttachedCoreSoundness

/-! Connect the general positive attachment theorem to the exact SAT graph.
The missing source-to-core layout is stated as a concrete coordinate
certificate, not assumed as an axiom or confused with satisfiability. -/

set_option autoImplicit false

namespace CPGSATCore

open CPGCoordinateCertificate CPGPolyline CPGScaledFreeWindow

structure CoreCertificate {nv nc no : Nat} (I : Instance nv nc no) where
  paths : List Path
  edges : List (Nat × Nat)
  valid : drawingCheck paths edges = true
  embed : I.Vertex → Fin paths.length
  injective : Function.Injective embed
  shape : ∀ x y, drawingAdj paths.length edges (embed x) (embed y) = I.adj x y
  previous : I.Attachment → Point
  last : I.Attachment → Point
  short : ∀ s, ShortEnd (paths.getD (embed s.val).val []) (previous s) (last s)
  free : ∀ s w, w ≠ embed s.val → last s ∉ ((checkedRepresentation valid).path w).piece.trace

namespace CoreCertificate

noncomputable section

variable {nv nc no : Nat} {I : Instance nv nc no} (C : CoreCertificate I)

local instance : DecidableEq I.Attachment := Classical.decEq _

def endpoints : CPGAllAttachments.Endpoints C.valid I.Attachment where
  target := fun s => C.embed s.val
  injective := by intro s t h; exact Subtype.ext (C.injective h)
  previous := C.previous
  last := C.last
  short := C.short
  free := C.free

abbrev Label := Fin C.paths.length ⊕ (I.Attachment × Fin 52)

instance : Fintype C.Label := by unfold Label Instance.Attachment; infer_instance

noncomputable def placed : IndexedDrawing C.Label :=
  Classical.choose C.endpoints.exists_all_attachments

theorem placed_shape : C.placed.adj = C.endpoints.graph :=
  (Classical.choose_spec C.endpoints.exists_all_attachments).1

theorem placed_bends (u : C.Label) : (C.placed.path u).segments ≤ 3 :=
  (Classical.choose_spec C.endpoints.exists_all_attachments).2 u

def labelMap : I.FullVertex → C.Label
  | .inl x => .inl (C.embed x)
  | .inr sa => .inr sa

theorem labelMap_injective : Function.Injective C.labelMap := by
  intro x y h
  cases x with
  | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (C.injective (Sum.inl.inj h))
      | inr y => contradiction
  | inr x =>
      cases y with
      | inl y => contradiction
      | inr y => exact congrArg Sum.inr (Sum.inr.inj h)

theorem graph_shape (x y : I.FullVertex) :
    C.endpoints.graph (C.labelMap x) (C.labelMap y) = I.fullAdj x y := by
  cases x with
  | inl x =>
      cases y with
      | inl y => exact C.shape x y
      | inr sa =>
          simp [CPGAllAttachments.Endpoints.graph,endpoints,labelMap,Instance.fullAdj,
            C.injective.eq_iff,CPGGadget.root,CPGGadget.copy]
  | inr sa =>
      cases y with
      | inl y =>
          simp [CPGAllAttachments.Endpoints.graph,endpoints,labelMap,Instance.fullAdj,
            C.injective.eq_iff,CPGGadget.root,CPGGadget.copy]
      | inr tb =>
          simp [CPGAllAttachments.Endpoints.graph,endpoints,labelMap,Instance.fullAdj,Subtype.ext_iff]

noncomputable def toFullDrawing : FullDrawing I where
  size := Fintype.card C.Label
  representation := C.placed.finite
  embed := fun x => Fintype.equivFin C.Label (C.labelMap x)
  injective := (Fintype.equivFin C.Label).injective.comp C.labelMap_injective
  shape := by
    intro x y
    simp only [IndexedDrawing.finite,IndexedDrawing.reindex,Equiv.symm_apply_apply]
    rw [C.placed_shape]
    exact C.graph_shape x y

theorem full_bends (v : Fin C.toFullDrawing.size) :
    (C.toFullDrawing.representation.path v).segments ≤ 3 :=
  C.placed_bends ((Fintype.equivFin C.Label).symm v)

include C in
theorem exists_full_B2 : ∃ D : FullDrawing I,
    ∀ v, (D.representation.path v).segments ≤ 3 := ⟨C.toFullDrawing,C.full_bends⟩

include C in
theorem source_satisfiable : I.Satisfiable := C.toFullDrawing.source_satisfiable

#print axioms graph_shape
#print axioms exists_full_B2
#print axioms source_satisfiable

end

end CoreCertificate
end CPGSATCore
