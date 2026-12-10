import FirstReturnComposition
import EdgeErasureRotation

/-! The explicit erased node map is the first return of the original node
permutation to surviving darts, including both splice corners. -/

set_option autoImplicit false

namespace CPGErasureFirstReturn
open Complexity CPGFirstReturn CPGEdgeErasureRotation

theorem fresh_not_old {n : Nat} (y : Fin 2) :
    ¬Set.range (Fin.castAdd 2 : Fin n → Fin (n+2)) (Fin.natAdd n y) := by
  rintro ⟨x,hx⟩
  have hv := congrArg (fun z : Fin (n+2) => z.val) hx
  have hlt := x.isLt
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
  omega

theorem induces {n : Nat} (H : Hypermap (n+2)) (D : Boundary H) :
    Induces H.node (eraseMap H D).node (Fin.castAdd 2) := by
  intro x
  by_cases ha : x=D.a
  · subst x
    refine ⟨2,by omega,?_,?_⟩
    · change H.node (H.node (Fin.castAdd 2 D.a))=
        Fin.castAdd 2 (nodeProjection H D (H.node (Fin.castAdd 2 D.a)))
      rw [D.node_a,D.node_zero]
      simp [nodeProjection]
    · intro k hk hk'
      have he : k=1 := by omega
      simpa only [he,iterate,D.node_a] using fresh_not_old (n:=n) 0
  · by_cases hb : x=D.b
    · subst x
      refine ⟨2,by omega,?_,?_⟩
      · change H.node (H.node (Fin.castAdd 2 D.b))=
          Fin.castAdd 2 (nodeProjection H D (H.node (Fin.castAdd 2 D.b)))
        rw [D.node_b,D.node_one]
        simp [nodeProjection]
      · intro k hk hk'
        have he : k=1 := by omega
        simpa only [he,iterate,D.node_b] using fresh_not_old (n:=n) 1
    · exact ⟨1,by omega,(recover_node H D x ha hb).symm,by intro k hk hk'; omega⟩

theorem preserves_source {n : Nat} (H : Hypermap (n+2)) (D : Boundary H) (p : Nat → Nat)
    (ho : Induces p H.node Fin.val) : Induces p (eraseMap H D).node Fin.val := by
  have h := induces_comp (fun _ _ h => Fin.ext h) ho (induces H D)
  exact h

#print axioms induces
#print axioms preserves_source

end CPGErasureFirstReturn
