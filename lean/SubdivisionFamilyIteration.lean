import SubdivisionFamilyState

/-! A finite family of the specified three-subdivision steps can be completed.
Built records the exact steps for subsequent edge classification; the endpoint
and size invariants alone are not asserted to identify the final graph. -/

set_option autoImplicit false

namespace CPGSubdivisionFamily
open Complexity Complexity.Planar CPGSubdivisionState

variable {R V : Type} [DecidableEq R] (S₀ : State V)
  (a : R → Fin S₀.n) (w : R → Fin 3 → V)
  (hn : ∀ r, a r≠S₀.map.node (a r)) (ha : Function.Injective a)
  (hw : Function.Injective (fun p : R × Fin 3 => w p.1 p.2))
  (hf : ∀ x r i, S₀.label x≠w r i)

inductive Built : {done : Finset R} → Frame S₀ a w done → Prop
  | initial : Built (Frame.initial hn)
  | add {done : Finset R} (S : Frame S₀ a w done) (h : Built S) (r : R) (hr : r∉done) :
      Built (S.step ha hw hf r hr)

theorem exists_built (done : Finset R) : ∃ S : Frame S₀ a w done, Built S₀ a w hn ha hw hf S := by
  induction done using Finset.induction_on with
  | empty => exact ⟨Frame.initial hn,Built.initial⟩
  | @insert r done hr ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨S.step ha hw hf r hr,Built.add S hS r hr⟩

theorem exists_full [Fintype R] : ∃ S : Frame S₀ a w Finset.univ, Built S₀ a w hn ha hw hf S :=
  exists_built S₀ a w hn ha hw hf Finset.univ

namespace Frame
variable {S₀ a w}

theorem full_selected [Fintype R] (S : Frame S₀ a w Finset.univ) (r : R) :
    S.state.label (S.old (a r))=w r 2 := by
  rw [S.selected,if_pos (Finset.mem_univ r)]

#print axioms full_selected
end Frame

#print axioms exists_built
#print axioms exists_full

end CPGSubdivisionFamily
