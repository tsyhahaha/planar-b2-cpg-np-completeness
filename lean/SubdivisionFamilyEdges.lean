import SubdivisionFamilyStepEdges

/-! Exact edge classification for an arbitrary finite family of subdivisions.
Every chain edge survives all subsequent steps, and every final dart is either
original or a chain dart. These are statements about the fixed vertex labels. -/

set_option autoImplicit false

namespace CPGSubdivisionFamily
open Complexity Complexity.Planar CPGSubdivisionState

variable {R V : Type} [DecidableEq R] {S₀ : State V}
  {a : R → Fin S₀.n} {w : R → Fin 3 → V}
  {hn : ∀ r, a r≠S₀.map.node (a r)} {ha : Function.Injective a}
  {hw : Function.Injective (fun p : R × Fin 3 => w p.1 p.2)}
  {hf : ∀ x r i, S₀.label x≠w r i}

namespace Built

theorem classify_dart {done : Finset R} {S : Frame S₀ a w done}
    (h : Built S₀ a w hn ha hw hf S) (x : Fin S.state.n) :
    (∃ z : Fin S₀.n, x=S.old z) ∨ ∃ r∈done, S.IsNew x ∧
      CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r)
        (S.state.label x) (S.state.label (S.state.map.edge x)) := by
  induction h with
  | initial => exact Or.inl ⟨x,rfl⟩
  | @add done S h r hr ih =>
    rcases Frame.step_dart_cases hw hf S r hr x with ⟨y,rfl⟩|⟨i,y,rfl⟩
    · rcases ih y with ⟨z,rfl⟩|⟨s,hs,hy,hc⟩
      · exact Or.inl ⟨z,rfl⟩
      · refine Or.inr ⟨s,Finset.mem_insert_of_mem hs,Frame.lift_new ha hw hf S r hr y hy,?_⟩
        change CPGSubdivisionTriple.ChainEdge S₀ (a s) (w s)
          ((Frame.next hw hf S r hr).label (Frame.liftOld hw hf S r hr y))
          ((Frame.next hw hf S r hr).label ((Frame.next hw hf S r hr).map.edge
            (Frame.liftOld hw hf S r hr y)))
        rw [Frame.lift_edge,Frame.lift_label hw hf S r hr y (hy.1 (a r)),
          Frame.lift_label hw hf S r hr (S.state.map.edge y) (hy.2 (a r))]
        exact hc
    · exact Or.inr ⟨r,Finset.mem_insert_self _ _,Frame.new_isNew ha hw hf S r hr i y,
        Frame.new_chain hw hf S r hr i y⟩

theorem chain_survives {done : Finset R} {S : Frame S₀ a w done}
    (h : Built S₀ a w hn ha hw hf S) (r : R) (hr : r∈done) (u v : V)
    (hc : CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r) u v) :
    ∃ x : Fin S.state.n, S.IsNew x ∧ S.state.label x=u ∧ S.state.label (S.state.map.edge x)=v := by
  induction h with
  | initial => simp at hr
  | @add done S h s hs ih =>
    rcases Finset.mem_insert.mp hr with hrs|hr
    · subst r
      exact Frame.chain_witness ha hw hf S s hs u v hc
    · obtain ⟨x,hx,hu,hv⟩ := ih hr
      refine ⟨Frame.liftOld hw hf S s hs x,Frame.lift_new ha hw hf S s hs x hx,?_,?_⟩
      · change (Frame.next hw hf S s hs).label (Frame.liftOld hw hf S s hs x)=u
        rw [Frame.lift_label hw hf S s hs x (hx.1 (a s))]
        exact hu
      · change (Frame.next hw hf S s hs).label ((Frame.next hw hf S s hs).map.edge
          (Frame.liftOld hw hf S s hs x))=v
        rw [Frame.lift_edge,Frame.lift_label hw hf S s hs (S.state.map.edge x) (hx.2 (a s))]
        exact hv

theorem adj_iff {done : Finset R} {S : Frame S₀ a w done}
    (h : Built S₀ a w hn ha hw hf S) (u v : V) :
    S.state.Adj u v ↔
      (∃ z : Fin S₀.n, S.state.label (S.old z)=u ∧ S.state.label (S.old (S₀.map.edge z))=v) ∨
      ∃ r∈done, CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r) u v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    rcases h.classify_dart x with ⟨z,rfl⟩|⟨r,hr,_,hc⟩
    · exact Or.inl ⟨z,hu,by rw [S.edge] at hv; exact hv⟩
    · exact Or.inr ⟨r,hr,by rw [hu,hv] at hc; exact hc⟩
  · rintro (⟨z,hu,hv⟩|⟨r,hr,hc⟩)
    · exact ⟨S.old z,hu,by rw [S.edge]; exact hv⟩
    · obtain ⟨x,_,hu,hv⟩ := h.chain_survives r hr u v hc
      exact ⟨x,hu,hv⟩

#print axioms classify_dart
#print axioms chain_survives
#print axioms adj_iff

end Built

def OriginalEnd (S₀ : State V) (a : R → Fin S₀.n) (w : R → Fin 3 → V)
    (x : Fin S₀.n) (u : V) : Prop :=
  (∃ r, a r=x ∧ w r 2=u) ∨ ((∀ r, a r≠x) ∧ S₀.label x=u)

namespace Frame

theorem full_original_end_iff [Fintype R] (S : Frame S₀ a w Finset.univ)
    (x : Fin S₀.n) (u : V) : S.state.label (S.old x)=u ↔ OriginalEnd S₀ a w x u := by
  constructor
  · intro hu
    by_cases he : ∃ r, a r=x
    · obtain ⟨r,rfl⟩ := he
      exact Or.inl ⟨r,rfl,(S.full_selected r).symm.trans hu⟩
    · have hn : ∀ r, a r≠x := fun r hr => he ⟨r,hr⟩
      exact Or.inr ⟨hn,(S.other x hn).symm.trans hu⟩
  · rintro (⟨r,rfl,hu⟩|⟨hx,hu⟩)
    · exact (S.full_selected r).trans hu
    · exact (S.other x hx).trans hu

#print axioms full_original_end_iff
end Frame

namespace Built

theorem full_adj_iff [Fintype R] {S : Frame S₀ a w Finset.univ}
    (h : Built S₀ a w hn ha hw hf S) (u v : V) :
    S.state.Adj u v ↔
      (∃ z : Fin S₀.n, OriginalEnd S₀ a w z u ∧ OriginalEnd S₀ a w (S₀.map.edge z) v) ∨
      ∃ r, CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r) u v := by
  rw [h.adj_iff]
  simp only [S.full_original_end_iff,Finset.mem_univ,true_and]

#print axioms full_adj_iff
end Built
end CPGSubdivisionFamily
