import ComponentRoots
import CofacialEdgeRotation

/-! Adding one edge can merge at most two existing components. The merged
component labels are checked on every actual edge/node/face step. -/

set_option autoImplicit false

namespace CPGEdgeInsertionComponents
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGComponentRoots
open CPGCofacialEdgeRotation

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

noncomputable def merged (x : Fin n) : Fin n :=
  if root G x=root G b then root G a else root G x

theorem merged_a : merged G a b a=root G a := by simp [merged]
theorem merged_b : merged G a b b=root G a := by simp [merged]

theorem merged_reach {x y : Fin n} (h : Reach G x y) : merged G a b x=merged G a b y := by
  simp only [merged,root_invariant G h]

noncomputable def label : Fin (n+2) → Fin n := Fin.addCases (merged G a b) (fun _ => root G a)

@[simp] theorem label_old (x : Fin n) : label G a b (old x)=merged G a b x := by simp [label]
@[simp] theorem label_fresh (y : Fin 2) : label G a b (fresh y)=root G a := by simp [label]

theorem label_steps (x y : Fin (n+2)) (hs : Linked.Step H x y) : label G a b x=label G a b y := by
  rcases hs with he|hn|hf <;> subst y
  · induction x using Fin.addCases with
    | left x =>
      simpa only [edge_old,label_old] using
        merged_reach G a b (reach_step G (Or.inl (rfl : G.edge x=G.edge x)))
    | right y => simp
  · induction x using Fin.addCases with
    | left x =>
      have hs := merged_reach G a b (reach_step G (Or.inr (Or.inl (rfl : G.node x=G.node x))))
      by_cases ha : x=a
      · simp [ha,merged_a]
      · by_cases hb : x=b
        · simp [hb,Ne.symm hne,merged_b]
        · simpa [ha,hb] using hs
    | right y =>
      fin_cases y
      · have hs := merged_reach G a b (reach_step G (Or.inr (Or.inl (rfl : G.node a=G.node a))))
        simpa [merged_a] using hs
      · have hs := merged_reach G a b (reach_step G (Or.inr (Or.inl (rfl : G.node b=G.node b))))
        simpa [merged_b] using hs
  · induction x using Fin.addCases with
    | left x =>
      have hs := merged_reach G a b (reach_step G (Or.inr (Or.inr (rfl : G.face x=G.face x))))
      by_cases ha : G.face x=a
      · simpa [ha,merged_a] using hs
      · by_cases hb : G.face x=b
        · simpa [hb,Ne.symm hne,merged_b] using hs
        · simpa [ha,hb] using hs
    | right y => fin_cases y <;> simp [merged_a,merged_b]

theorem components_drop_le_one : G.componentCount ≤ (H).componentCount+1 := by
  apply components_le_add_one G H old (label G a b) (root G b)
  · intro x y h
    exact label_reach H (label G a b) (label_steps G a b hne) h
  · intro x hx
    simp [merged,hx]

#print axioms merged_reach
#print axioms label_steps
#print axioms components_drop_le_one

end CPGEdgeInsertionComponents
