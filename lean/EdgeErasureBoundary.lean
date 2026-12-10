import EdgeErasureRotation

/-! Derive the erasure boundary from the actual source graph edge pairing and
the two old successors of its last edge. The predecessor corners are obtained
from the source node permutation, not supplied as unproved extra data.
-/

set_option autoImplicit false

namespace CPGEdgeErasureBoundary
open Complexity Complexity.Planar CPGEdgeErasureRotation

theorem exists_corner {n : Nat} (H : Hypermap (n+2)) (u v : Fin n)
    (h0 : H.node (Fin.natAdd n 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd n 1)=Fin.castAdd 2 v) (j : Fin 2) :
    ∃ a : Fin n, H.node (Fin.castAdd 2 a)=Fin.natAdd n j := by
  have hnew (y : Fin 2) : ∃ w : Fin n, H.node (Fin.natAdd n y)=Fin.castAdd 2 w := by
    fin_cases y
    · exact ⟨u,by simpa using h0⟩
    · exact ⟨v,by simpa using h1⟩
  obtain ⟨x,hx⟩ := surj (hm_node_inj H) (Fin.natAdd n j)
  induction x using Fin.addCases with
  | left x => exact ⟨x,hx⟩
  | right y =>
    obtain ⟨w,hw⟩ := hnew y
    have he := hw.symm.trans hx
    have hv := congrArg (fun z : Fin (n+2) => z.val) he
    have := w.isLt
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
    omega

noncomputable def from_successors {n : Nat} (H : Hypermap (n+2)) (edge : Fin n → Fin n)
    (he : ∀ x, H.edge (Fin.castAdd 2 x)=Fin.castAdd 2 (edge x))
    (hf : ∀ y, H.edge (Fin.natAdd n y)=Fin.natAdd n (if y=0 then 1 else 0))
    (u v : Fin n) (h0 : H.node (Fin.natAdd n 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd n 1)=Fin.castAdd 2 v) : Boundary H where
  edge := edge
  a := Classical.choose (exists_corner H u v h0 h1 0)
  b := Classical.choose (exists_corner H u v h0 h1 1)
  u := u
  v := v
  edge_old := he
  edge_fresh := hf
  node_a := Classical.choose_spec (exists_corner H u v h0 h1 0)
  node_b := Classical.choose_spec (exists_corner H u v h0 h1 1)
  node_zero := h0
  node_one := h1

variable {e : Nat} (H : Hypermap (2*e+2)) (hp : IsGraphEdge H.edge)

include hp in
theorem edge_old_bound (x : Fin (2*e)) : (H.edge (Fin.castAdd 2 x)).val < 2*e := by
  have hx := x.isLt
  rcases graphEdge_val hp (Fin.castAdd 2 x) with ⟨h0,hv⟩|⟨h1,hv⟩ <;>
    simp only [Fin.val_castAdd] at * <;> omega

def prefixEdge (x : Fin (2*e)) : Fin (2*e) := ⟨(H.edge (Fin.castAdd 2 x)).val,edge_old_bound H hp x⟩

theorem prefixEdge_old (x : Fin (2*e)) : H.edge (Fin.castAdd 2 x)=Fin.castAdd 2 (prefixEdge H hp x) :=
  Fin.ext rfl

include hp in
theorem edge_fresh (y : Fin 2) : H.edge (Fin.natAdd (2*e) y)=Fin.natAdd (2*e) (if y=0 then 1 else 0) := by
  fin_cases y
  · apply Fin.ext
    change (H.edge (Fin.natAdd (2*e) 0)).val=2*e+1
    simpa using hp (Fin.natAdd (2*e) 0)
  · apply Fin.ext
    change (H.edge (Fin.natAdd (2*e) 1)).val=2*e
    simpa [show (2*e+1)%2=1 by omega,show Nat.beq 1 0=false by decide] using hp (Fin.natAdd (2*e) 1)

theorem prefixEdge_graph : IsGraphEdge (prefixEdge H hp) := by
  intro x
  exact hp (Fin.castAdd 2 x)

noncomputable def graphBoundary (u v : Fin (2*e))
    (h0 : H.node (Fin.natAdd (2*e) 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd (2*e) 1)=Fin.castAdd 2 v) : Boundary H :=
  from_successors H (prefixEdge H hp) (prefixEdge_old H hp) (edge_fresh H hp) u v h0 h1

theorem erased_graph (u v : Fin (2*e))
    (h0 : H.node (Fin.natAdd (2*e) 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd (2*e) 1)=Fin.castAdd 2 v) :
    IsGraphEdge (eraseMap H (graphBoundary H hp u v h0 h1)).edge := prefixEdge_graph H hp

#print axioms exists_corner
#print axioms edge_old_bound
#print axioms erased_graph

end CPGEdgeErasureBoundary
