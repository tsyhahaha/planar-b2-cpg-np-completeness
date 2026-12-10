import OwnedDartEnds

/-! Every assembled edge is either an original incidence or an edge of a
specified installed patch. Conversely every such patch edge survives. This
classification is exact in both directions and uses the Built derivation. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState
open Complexity Complexity.Planar

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}

namespace Built
variable {S₀ : State arity owner order ∅} {D : (v : U) → Patch arity owner order v}
  {done : Finset U} {S : State arity owner order done} (h : Built S₀ D S)

theorem classify_dart : ∀ x : Fin S.n,
    (∃ z : Fin S₀.n, x=h.initialDart z) ∨
    ∃ v∈done, ∃ y : Fin (D v).n,
      S.ends x=Sum.inr ((D v).label y) ∧
      S.ends (S.map.edge x)=Sum.inr ((D v).label ((D v).map.edge y)) := by
  induction h with
  | initial => intro x; exact Or.inl ⟨x,rfl⟩
  | @add done S h v hv ih =>
    intro x
    induction x using Fin.addCases with
    | left x =>
      rcases ih x with ⟨z,hz⟩|⟨w,hw,y,hy,he⟩
      · left
        refine ⟨z,?_⟩
        rw [initialDart_add,hz]
      · right
        refine ⟨w,Finset.mem_insert_of_mem hw,y,Step.old_right S v hv (D v) x _ hy,?_⟩
        change (Step.step S v hv (D v)).ends
          ((Step.map S v hv (D v)).edge (Fin.castAdd (D v).n x))=_
        rw [Step.map,CPGMultiportSplice.edge_old]
        exact Step.old_right S v hv (D v) (S.map.edge x) _ he
    | right y =>
      right
      refine ⟨v,Finset.mem_insert_self _ _,y,Step.fresh_end S v hv (D v) y,?_⟩
      change (Step.step S v hv (D v)).ends
        ((Step.map S v hv (D v)).edge (Fin.natAdd S.n y))=_
      rw [Step.map,CPGMultiportSplice.edge_fresh]
      exact Step.fresh_end S v hv (D v) _

include h in
theorem patch_edge_survives : ∀ v∈done, ∀ y : Fin (D v).n,
    ∃ x : Fin S.n,
      S.ends x=Sum.inr ((D v).label y) ∧
      S.ends (S.map.edge x)=Sum.inr ((D v).label ((D v).map.edge y)) := by
  induction h with
  | initial => simp
  | @add done S h v hv ih =>
    intro w hw y
    rcases Finset.mem_insert.mp hw with hw|hw
    · subst w
      refine ⟨Fin.natAdd S.n y,Step.fresh_end S v hv (D v) y,?_⟩
      change (Step.step S v hv (D v)).ends
        ((Step.map S v hv (D v)).edge (Fin.natAdd S.n y))=_
      rw [Step.map,CPGMultiportSplice.edge_fresh]
      exact Step.fresh_end S v hv (D v) _
    · obtain ⟨x,hx,he⟩ := ih w hw y
      refine ⟨Fin.castAdd (D v).n x,Step.old_right S v hv (D v) x _ hx,?_⟩
      change (Step.step S v hv (D v)).ends
        ((Step.map S v hv (D v)).edge (Fin.castAdd (D v).n x))=_
      rw [Step.map,CPGMultiportSplice.edge_old]
      exact Step.old_right S v hv (D v) _ _ he

theorem final_edge_iff [Fintype U] {S : State arity owner order Finset.univ}
    (h : Built S₀ D S) (a b : V) :
    (∃ x : Fin S.n, S.ends x=Sum.inr a ∧ S.ends (S.map.edge x)=Sum.inr b) ↔
    (∃ z : Fin S₀.n, sourceTarget S₀ D z=a ∧ sourceTarget S₀ D (S₀.map.edge z)=b) ∨
    (∃ v : U, ∃ y : Fin (D v).n, (D v).label y=a ∧ (D v).label ((D v).map.edge y)=b) := by
  constructor
  · rintro ⟨x,ha,hb⟩
    rcases h.classify_dart x with ⟨z,rfl⟩|⟨v,_,y,hy,he⟩
    · left
      refine ⟨z,?_,?_⟩
      · exact Sum.inr.inj ((h.final_initial_end z).symm.trans ha)
      · rw [h.initialDart_edge] at hb
        exact Sum.inr.inj ((h.final_initial_end (S₀.map.edge z)).symm.trans hb)
    · exact Or.inr ⟨v,y,Sum.inr.inj (hy.symm.trans ha),Sum.inr.inj (he.symm.trans hb)⟩
  · rintro (⟨z,ha,hb⟩|⟨v,y,ha,hb⟩)
    · refine ⟨h.initialDart z,?_,?_⟩
      · rw [h.final_initial_end,ha]
      · rw [h.initialDart_edge,h.final_initial_end,hb]
    · obtain ⟨x,hx,he⟩ := h.patch_edge_survives v (Finset.mem_univ v) y
      exact ⟨x,hx.trans (congrArg Sum.inr ha),he.trans (congrArg Sum.inr hb)⟩

#print axioms classify_dart
#print axioms patch_edge_survives
#print axioms final_edge_iff

end Built
end CPGMultiportOwnedState
