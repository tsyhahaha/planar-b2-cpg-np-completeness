import CorePatchCoverage

/-! Every core edge is either entirely in the active patches or one of the
four middle connector edges. This partition uses the unchanged core adjacency,
including dummy clause vertices; it does not require a source formula. -/

set_option autoImplicit false

namespace CPGCoreConnectorEdgeDecomposition
open CPGSATCore CPGCorePatchCoverage

variable {nv nc no : Nat} (I : Instance nv nc no)

def MiddleEdge (u v : I.Vertex) : Prop :=
  ∃ o : Fin no, ∃ i : Fin 4,
    (I.connector o ⟨i.val+1,by have := i.isLt; omega⟩=u ∧
      I.connector o ⟨i.val+2,by have := i.isLt; omega⟩=v) ∨
    (I.connector o ⟨i.val+2,by have := i.isLt; omega⟩=u ∧
      I.connector o ⟨i.val+1,by have := i.isLt; omega⟩=v)

theorem middle_symmetric (u v : I.Vertex) (h : MiddleEdge I u v) : MiddleEdge I v u := by
  rcases h with ⟨o,i,⟨hu,hv⟩|⟨hu,hv⟩⟩
  · exact ⟨o,i,Or.inr ⟨hv,hu⟩⟩
  · exact ⟨o,i,Or.inl ⟨hv,hu⟩⟩

theorem middle_adjacent (u v : I.Vertex) (h : MiddleEdge I u v) : I.adj u v=true := by
  rcases h with ⟨o,i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [Instance.adj,Instance.connector,CPGConnector.adjacent,Nat.add_assoc]

theorem inactive_vertex (x : I.Vertex) (hx : ¬ Active I x) :
    ∃ o : Fin no, ∃ a : Fin 7, x=I.connector o a ∧ 2≤a.val ∧ a.val<5 := by
  rcases x with ⟨v,a⟩|⟨c,a⟩|⟨o,a⟩|d
  · exact False.elim (hx trivial)
  · exact False.elim (hx trivial)
  · refine ⟨o,a,rfl,?_,?_⟩ <;> simp only [Active,not_or,not_lt,not_le] at hx <;> omega
  · exact False.elim (hx trivial)

private theorem middle_indices : ∀ a b : Fin 7, 2≤a.val → a.val<5 →
    CPGConnector.adjacent a b=true → ∃ i : Fin 4,
      ((⟨i.val+1,by have := i.isLt; omega⟩ : Fin 7)=a ∧ ⟨i.val+2,by have := i.isLt; omega⟩=b) ∨
      ((⟨i.val+2,by have := i.isLt; omega⟩ : Fin 7)=a ∧ ⟨i.val+1,by have := i.isLt; omega⟩=b) := by
  decide

theorem inactive_neighbor (o : Fin no) (a : Fin 7) (ha : 2≤a.val) (hb : a.val<5)
    (y : I.Vertex) (h : I.adj (I.connector o a) y=true) : MiddleEdge I (I.connector o a) y := by
  rcases y with ⟨v,b⟩|⟨c,b⟩|⟨p,b⟩|d
  · simp [Instance.adj,Instance.connector,Instance.connectorVariable] at h
    omega
  · simp [Instance.adj,Instance.connector,Instance.connectorClause] at h
    omega
  · have hh : o=p ∧ CPGConnector.adjacent a b=true := by
      simpa [Instance.adj,Instance.connector] using h
    have he := hh.1
    subst p
    obtain ⟨i,⟨hia,hib⟩|⟨hia,hib⟩⟩ := middle_indices a b ha hb hh.2
    · exact ⟨o,i,Or.inl ⟨congrArg (I.connector o) hia,congrArg (I.connector o) hib⟩⟩
    · exact ⟨o,i,Or.inr ⟨congrArg (I.connector o) hia,congrArg (I.connector o) hib⟩⟩
  · simp [Instance.adj,Instance.connector] at h

theorem adj_iff (u v : I.Vertex) : I.adj u v=true ↔
    (Active I u ∧ Active I v ∧ I.adj u v=true) ∨ MiddleEdge I u v := by
  constructor
  · intro h
    by_cases hu : Active I u
    · by_cases hv : Active I v
      · exact Or.inl ⟨hu,hv,h⟩
      · obtain ⟨o,a,rfl,ha,hb⟩ := inactive_vertex I v hv
        right
        apply middle_symmetric I
        apply inactive_neighbor I o a ha hb u
        rw [Instance.symmetric]
        exact h
    · obtain ⟨o,a,rfl,ha,hb⟩ := inactive_vertex I u hu
      exact Or.inr (inactive_neighbor I o a ha hb v h)
  · rintro (⟨_,_,h⟩|h)
    · exact h
    · exact middle_adjacent I u v h

#print axioms middle_symmetric
#print axioms middle_adjacent
#print axioms inactive_vertex
#print axioms inactive_neighbor
#print axioms adj_iff

end CPGCoreConnectorEdgeDecomposition
