import SubdivisionTriple

/-! Invariants for subdividing a finite family of distinct original darts.
All fresh labels are globally distinct and initially unused. Original dart
pairing, selected endpoints and support are tracked throughout the family. -/

set_option autoImplicit false

namespace CPGSubdivisionFamily
open Complexity Complexity.Planar CPGSubdivisionState

variable {R V : Type} [DecidableEq R] (S₀ : State V)
  (a : R → Fin S₀.n) (w : R → Fin 3 → V)

structure Frame (done : Finset R) where
  state : State V
  old : Fin S₀.n ↪ Fin state.n
  edge : ∀ x, state.map.edge (old x)=old (S₀.map.edge x)
  nonfixed : ∀ r, old (a r)≠state.map.node (old (a r))
  selected : ∀ r, state.label (old (a r))=(if r∈done then w r 2 else S₀.label (a r))
  other : ∀ x, (∀ r, a r≠x) → state.label (old x)=S₀.label x
  support : ∀ x, (∃ y, S₀.label y=state.label x) ∨ ∃ r∈done, ∃ i, state.label x=w r i
  count : state.e=S₀.e+3*done.card

namespace Frame
variable {S₀ a w}

noncomputable def initial (hn : ∀ r, a r≠S₀.map.node (a r)) : Frame S₀ a w ∅ where
  state := S₀
  old := Function.Embedding.refl _
  edge _ := rfl
  nonfixed := hn
  selected r := by simp
  other _ _ := rfl
  support x := Or.inl ⟨x,rfl⟩
  count := by simp

variable (ha : Function.Injective a)
  (hw : Function.Injective (fun p : R × Fin 3 => w p.1 p.2))
  (hf : ∀ x r i, S₀.label x≠w r i)
  {done : Finset R} (S : Frame S₀ a w done) (r : R) (hr : r∉done)

include hw hf hr in
theorem unused (x : Fin S.state.n) (i : Fin 3) : S.state.label x≠w r i := by
  intro he
  rcases S.support x with ⟨y,hy⟩|⟨s,hs,j,hj⟩
  · exact hf y r i (hy.trans he)
  · have heq := @hw (s,j) (r,i) (hj.symm.trans he)
    have hsr : s=r := congrArg Prod.fst heq
    exact hr (hsr ▸ hs)

include hw in
omit [DecidableEq R] in
theorem row_injective : Function.Injective (w r) := by
  intro i j he
  exact congrArg Prod.snd (@hw (r,i) (r,j) he)

noncomputable abbrev next : State V :=
  CPGSubdivisionTriple.third S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr)

noncomputable abbrev liftOld (x : Fin S.state.n) : Fin (next hw hf S r hr).n :=
  CPGSubdivisionTriple.old S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) x

noncomputable def step : Frame S₀ a w (insert r done) where
  state := next hw hf S r hr
  old := { toFun := fun x => liftOld hw hf S r hr (S.old x)
           inj' := (CPGSubdivisionTriple.old_injective S.state (S.old (a r)) (S.nonfixed r) (w r)
             (row_injective hw r) (unused hw hf S r hr)).comp S.old.injective }
  edge x := (CPGSubdivisionTriple.old_edge S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) (S.old x)).trans
      (congrArg (liftOld hw hf S r hr) (S.edge x))
  nonfixed s := CPGSubdivisionTriple.old_nonfixed S.state (S.old (a r)) (S.nonfixed r) (w r)
    (row_injective hw r) (unused hw hf S r hr) (S.old (a s)) (S.nonfixed s)
  selected s := by
    change (next hw hf S r hr).label (liftOld hw hf S r hr (S.old (a s)))=_
    erw [CPGSubdivisionTriple.old_label]
    by_cases hs : s=r
    · subst s
      rw [if_pos rfl]
      simp
    · have hn : S.old (a s)≠S.old (a r) := fun he => hs (ha (S.old.injective he))
      rw [if_neg hn,S.selected]
      simp [Finset.mem_insert,hs]
  other x hx := by
    change (next hw hf S r hr).label (liftOld hw hf S r hr (S.old x))=_
    have hn : S.old x≠S.old (a r) := fun he => hx r (S.old.injective he).symm
    erw [CPGSubdivisionTriple.old_label,if_neg hn]
    exact S.other x hx
  support x := by
    rcases CPGSubdivisionTriple.label_support S.state (S.old (a r)) (S.nonfixed r) (w r)
      (row_injective hw r) (unused hw hf S r hr) x with ⟨i,hi⟩|⟨y,hy⟩
    · exact Or.inr ⟨r,Finset.mem_insert_self _ _,i,hi⟩
    · rcases S.support y with ⟨z,hz⟩|⟨s,hs,i,hi⟩
      · exact Or.inl ⟨z,hz.trans hy⟩
      · exact Or.inr ⟨s,Finset.mem_insert_of_mem hs,i,hy.symm.trans hi⟩
  count := by
    change S.state.e+1+1+1=S₀.e+3*(insert r done).card
    rw [S.count]
    simp only [Finset.card_insert_of_notMem hr]
    omega

#print axioms initial
#print axioms unused
#print axioms row_injective
#print axioms step

end Frame
end CPGSubdivisionFamily
