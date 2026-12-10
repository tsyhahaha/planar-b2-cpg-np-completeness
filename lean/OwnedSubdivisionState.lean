import MultiportOwnedIteration
import SubdivisionState

/-! Forget source-side tags only after all patches have been installed.
The paired map and its dart indices are unchanged; only the endpoint type
is restricted to the existing right-side labels. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState.State
open Complexity Complexity.Planar CPGPlanarNodeOrbits

variable {U V : Type} [Fintype U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}
  (S : State arity owner order Finset.univ)

noncomputable def finalLabel (x : Fin S.n) : V := Classical.choose (full_no_source S x)

theorem finalLabel_end (x : Fin S.n) : S.ends x=Sum.inr (S.finalLabel x) :=
  Classical.choose_spec (full_no_source S x)

noncomputable def toSubdivision : CPGSubdivisionState.State V where
  n := S.n
  e := S.e
  even := S.even
  map := S.map
  pairing := S.pairing
  planar := S.planar
  label := S.finalLabel
  orbit x y := by rw [S.orbit,S.finalLabel_end,S.finalLabel_end,Sum.inr.injEq]

theorem subdivision_label_iff (x : Fin S.n) (v : V) :
    S.toSubdivision.label x=v ↔ S.ends x=Sum.inr v := by
  rw [S.finalLabel_end,Sum.inr.injEq]
  rfl

theorem subdivision_adj_iff (u v : V) : S.toSubdivision.Adj u v ↔
    ∃ x : Fin S.n, S.ends x=Sum.inr u ∧ S.ends (S.map.edge x)=Sum.inr v := by
  change (∃ x : Fin S.n, S.toSubdivision.label x=u ∧ S.toSubdivision.label (S.map.edge x)=v) ↔ _
  simp only [subdivision_label_iff]

#print axioms finalLabel_end
#print axioms toSubdivision
#print axioms subdivision_label_iff
#print axioms subdivision_adj_iff

end CPGMultiportOwnedState.State
