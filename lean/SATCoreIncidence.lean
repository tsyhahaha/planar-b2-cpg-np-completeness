import SATCoreGraph
import AttachmentFamilyShape

/-! Every vertex of the actual SAT core is incident with an edge, including
dummy terminators. This has no satisfiability or nonempty-input assumption. -/

set_option autoImplicit false

namespace CPGSATCore.Instance
open CPGAttachmentFamilyShape CPGPlanarGraphRelabel

variable {nv nc no : Nat} (I : Instance nv nc no)

theorem core_has_neighbor (x : I.Vertex) : ∃ y : I.Vertex, I.adj x y = true := by
  rcases x with ⟨v,a⟩|⟨c,a⟩|⟨o,a⟩|d
  · have h : ∀ a : Fin 5, ∃ b : Fin 5, wheelAdj a b = true := by decide
    obtain ⟨b,hb⟩ := h a
    exact ⟨.inl (v,b),by simpa [adj] using hb⟩
  · have h : ∀ a : Fin 7, ∃ b : Fin 7, clauseAdj a b = true := by decide
    obtain ⟨b,hb⟩ := h a
    exact ⟨.inr (.inl (c,b)),by simpa [adj] using hb⟩
  · have h : ∀ a : Fin 7, ∃ b : Fin 7, CPGConnector.adjacent a b = true := by decide
    obtain ⟨b,hb⟩ := h a
    exact ⟨.inr (.inr (.inl (o,b))),by simpa [adj] using hb⟩
  · refine ⟨I.port d.val.1 d.val.2 false,?_⟩
    simp [adj,port,portIndex,terminatorClause]
    have := d.val.2.isLt
    omega

theorem core_used (es : List (I.Vertex × I.Vertex)) (hshape : Realizes es I.adj) (x : I.Vertex) :
    Used es x := by
  obtain ⟨y,hy⟩ := I.core_has_neighbor x
  rcases (hshape x y).mpr hy with he|he
  · exact ⟨(x,y),he,Or.inl rfl⟩
  · exact ⟨(y,x),he,Or.inr rfl⟩

theorem core_incident (es : List (I.Vertex × I.Vertex)) (hshape : Realizes es I.adj) (x : I.Vertex) :
    Incident es x := incident_of_used (I.core_used es hshape x)

#print axioms core_has_neighbor
#print axioms core_incident

end CPGSATCore.Instance
