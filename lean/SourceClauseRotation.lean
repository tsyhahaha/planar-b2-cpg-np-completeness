import GridFilteredRotation

/-! Every source clause dart and its immediate successor survive spine
deletion. Its original clause rotation is therefore unchanged, pointwise. -/

set_option autoImplicit false

namespace CPGSourceClauseRotation
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb CPGFirstReturn

theorem node_eq_if_retained {n : Nat} (G : Hypermap n) (p : Nat → Nat)
    (ho : Induces p G.node Fin.val) (d : Fin n) (hk : p d.val < n) :
    (G.node d).val=p d.val := by
  exact unique ⟨G.node d,rfl⟩ ⟨⟨p d.val,hk⟩,rfl⟩ (ho d)
    (one p (Set.range (Fin.val : Fin n → Nat)) d.val)

theorem clause_next_kept {f : CNF} {d : Nat} (hd : isCl f d) : nxt f d < 2*nM f := by
  obtain ⟨hj,ht,_⟩ := cl_dart hd
  simp only [nxt,if_pos hd,clNext]
  have hb := off_add_lt f (oj f (d/2)) ((ot f (d/2)+1) % kl f (oj f (d/2))) hj
    (Nat.mod_lt _ (by omega))
  omega

theorem clause_rotation (f : CNF) (G : Hypermap (2*(incidenceGraph f).length))
    (ho : Induces (nxt f) G.node Fin.val) (d : Fin (2*(incidenceGraph f).length))
    (hd : isCl f d.val) : (G.node d).val=nxt f d.val := by
  apply node_eq_if_retained G (nxt f) ho d
  simpa only [CPGGridFilteredRotation.incidence_length] using clause_next_kept hd

#print axioms node_eq_if_retained
#print axioms clause_next_kept
#print axioms clause_rotation

end CPGSourceClauseRotation
