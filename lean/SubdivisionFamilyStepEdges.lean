import SubdivisionFamilyIteration

/-! Exact transport of nonoriginal edges through one family subdivision step.
Both darts of a new edge stay outside the original embedding; this prevents
later steps from redirecting either endpoint of a previously created chain. -/

set_option autoImplicit false

namespace CPGSubdivisionFamily
open Complexity Complexity.Planar CPGSubdivisionState

variable {R V : Type} [DecidableEq R] {S₀ : State V}
  {a : R → Fin S₀.n} {w : R → Fin 3 → V}

namespace Frame

def IsNew {done : Finset R} (S : Frame S₀ a w done) (x : Fin S.state.n) : Prop :=
  (∀ z, x≠S.old z) ∧ (∀ z, S.state.map.edge x≠S.old z)

variable (ha : Function.Injective a)
  (hw : Function.Injective (fun p : R × Fin 3 => w p.1 p.2))
  (hf : ∀ x r i, S₀.label x≠w r i)
  {done : Finset R} (S : Frame S₀ a w done) (r : R) (hr : r∉done)

theorem lift_injective : Function.Injective (liftOld hw hf S r hr) :=
  CPGSubdivisionTriple.old_injective S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr)

theorem lift_edge (x : Fin S.state.n) :
    (next hw hf S r hr).map.edge (liftOld hw hf S r hr x)=
      liftOld hw hf S r hr (S.state.map.edge x) :=
  CPGSubdivisionTriple.old_edge S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) x

theorem lift_label (x : Fin S.state.n) (hx : x≠S.old (a r)) :
    (next hw hf S r hr).label (liftOld hw hf S r hr x)=S.state.label x := by
  erw [CPGSubdivisionTriple.old_label,if_neg hx]

theorem lift_new (x : Fin S.state.n) (hx : S.IsNew x) :
    (S.step ha hw hf r hr).IsNew (liftOld hw hf S r hr x) := by
  constructor
  · intro z he
    exact hx.1 z (lift_injective hw hf S r hr he)
  · intro z he
    change (next hw hf S r hr).map.edge (liftOld hw hf S r hr x)=
      liftOld hw hf S r hr (S.old z) at he
    rw [lift_edge] at he
    exact hx.2 z (lift_injective hw hf S r hr he)

noncomputable abbrev newDart (i : Fin 3) (y : Fin 2) : Fin (next hw hf S r hr).n :=
  CPGSubdivisionTriple.fresh S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) i y

theorem new_edge (i : Fin 3) (y : Fin 2) :
    (next hw hf S r hr).map.edge (newDart hw hf S r hr i y)=
      newDart hw hf S r hr i (if y=0 then 1 else 0) :=
  CPGSubdivisionTriple.fresh_edge S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) i y

theorem new_isNew (i : Fin 3) (y : Fin 2) :
    (S.step ha hw hf r hr).IsNew (newDart hw hf S r hr i y) := by
  constructor
  · intro z
    exact CPGSubdivisionTriple.fresh_disjoint S.state (S.old (a r)) (S.nonfixed r) (w r)
      (row_injective hw r) (unused hw hf S r hr) i y (S.old z)
  · intro z
    change (next hw hf S r hr).map.edge (newDart hw hf S r hr i y)≠
      liftOld hw hf S r hr (S.old z)
    rw [new_edge]
    exact CPGSubdivisionTriple.fresh_disjoint S.state (S.old (a r)) (S.nonfixed r) (w r)
      (row_injective hw r) (unused hw hf S r hr) i _ (S.old z)

include hr in
theorem point_eq (i : Fin 4) :
    CPGSubdivisionTriple.point S.state (S.old (a r)) (w r) i=
      CPGSubdivisionTriple.point S₀ (a r) (w r) i := by
  unfold CPGSubdivisionTriple.point
  rw [S.selected,if_neg hr]

theorem new_label (i : Fin 3) (y : Fin 2) :
    (next hw hf S r hr).label (newDart hw hf S r hr i y)=
      (if y=0 then CPGSubdivisionTriple.point S₀ (a r) (w r) (Fin.castSucc i)
       else CPGSubdivisionTriple.point S₀ (a r) (w r) i.succ) := by
  erw [CPGSubdivisionTriple.fresh_label]
  rw [point_eq S r hr,point_eq S r hr]

theorem new_chain (i : Fin 3) (y : Fin 2) :
    CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r)
      ((next hw hf S r hr).label (newDart hw hf S r hr i y))
      ((next hw hf S r hr).label ((next hw hf S r hr).map.edge
        (newDart hw hf S r hr i y))) := by
  refine ⟨i,?_⟩
  rw [new_edge,new_label,new_label]
  fin_cases y <;> simp

theorem chain_witness (u v : V)
    (h : CPGSubdivisionTriple.ChainEdge S₀ (a r) (w r) u v) :
    ∃ x : Fin (S.step ha hw hf r hr).state.n,
      (S.step ha hw hf r hr).IsNew x ∧
      (S.step ha hw hf r hr).state.label x=u ∧
      (S.step ha hw hf r hr).state.label ((S.step ha hw hf r hr).state.map.edge x)=v := by
  rcases h with ⟨i,⟨hu,hv⟩|⟨hu,hv⟩⟩
  · refine ⟨newDart hw hf S r hr i 0,new_isNew ha hw hf S r hr i 0,?_,?_⟩
    · change (next hw hf S r hr).label (newDart hw hf S r hr i 0)=u
      rw [new_label]; simpa using hu
    · change (next hw hf S r hr).label ((next hw hf S r hr).map.edge
        (newDart hw hf S r hr i 0))=v
      rw [new_edge,new_label]; simpa using hv
  · refine ⟨newDart hw hf S r hr i 1,new_isNew ha hw hf S r hr i 1,?_,?_⟩
    · change (next hw hf S r hr).label (newDart hw hf S r hr i 1)=u
      rw [new_label]; simpa using hu
    · change (next hw hf S r hr).label ((next hw hf S r hr).map.edge
        (newDart hw hf S r hr i 1))=v
      rw [new_edge,new_label]; simpa using hv

theorem step_dart_cases (x : Fin (next hw hf S r hr).n) :
    (∃ y : Fin S.state.n, x=liftOld hw hf S r hr y) ∨
      ∃ i y, x=newDart hw hf S r hr i y :=
  CPGSubdivisionTriple.dart_cases S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) x

#print axioms lift_injective
#print axioms lift_edge
#print axioms lift_label
#print axioms lift_new
#print axioms new_edge
#print axioms new_isNew
#print axioms point_eq
#print axioms new_label
#print axioms new_chain
#print axioms chain_witness
#print axioms step_dart_cases

end Frame
end CPGSubdivisionFamily
