import VertexSplitPlanarity

/-! Exact node orbits of the vertex split: the first-hit arc forms one new
node, its old-cycle complement forms the other, and other nodes are preserved.
-/

set_option autoImplicit false

namespace CPGVertexSplitOrbits
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPermutationCut
open CPGVertexSplitRotation CPGVertexSplitPlanarity

variable {n : Nat} (G : Hypermap n) (a b : Fin n)
    (he : Function.Involutive G.edge) (hne : a ≠ b) (C : Cut G.node a b)

local notation "H" => splitMap G a b he hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

theorem arc_iterate (k : Nat) (hk : k < C.length) :
    iterate (H).node k (old a) = old (iterate G.node k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ha : G.node (iterate G.node k a) ≠ a := by
      rw [←iterate_succ' G.node k a]
      exact C.no_return (by omega) (by omega)
    have hb : G.node (iterate G.node k a) ≠ b := by
      rw [←iterate_succ' G.node k a]
      exact C.first (k+1) hk
    rw [iterate_succ',ih (by omega),node_old,if_neg ha,if_neg hb,iterate_succ']

theorem arc_reached {x : Fin n} (hx : C.Member x) : Orbit (H).node (old a) (old x) := by
  obtain ⟨k,hk,rfl⟩ := hx
  exact ⟨k,arc_iterate G a b he hne C k hk⟩

theorem representative_step (x : Fin n) :
    Orbit (H).node (representative G a b C x) (representative G a b C (G.node x)) := by
  classical
  by_cases hx : C.Member x
  · by_cases hn : C.Member (G.node x)
    · simp only [representative,if_pos hx,if_pos hn]
      exact orbit_refl _ _
    · have hb : G.node x = b := by
        by_contra hb
        have ha : G.node x ≠ a := fun h => C.not_member_before_a h hx
        exact hn ((C.member_next (hm_node_inj G) ha hb).mpr hx)
      simpa [representative,hx,hb] using orbit_refl (H).node (old b)
  · by_cases ha : G.node x = a
    · have hn : C.Member (G.node x) := ha ▸ C.member_a
      simp only [representative,if_neg hx,if_pos hn]
      exact ⟨2,by simp [iterate,ha]⟩
    · have hb : G.node x ≠ b := fun h => hx (C.member_before_b (hm_node_inj G) h)
      have hn : ¬ C.Member (G.node x) := fun h => hx ((C.member_next (hm_node_inj G) ha hb).mp h)
      simp only [representative,if_neg hx,if_neg hn]
      exact ⟨1,by simp [iterate,ha,hb]⟩

theorem old_orbit_of_label (x y : Fin n)
    (h : nodeLabel G a b C (old x) = nodeLabel G a b C (old y)) :
    Orbit (H).node (old x) (old y) := by
  classical
  by_cases hx : C.Member x <;> by_cases hy : C.Member y
  · exact orbit_trans (H).node
      (orbit_symm (hm_node_inj H) (arc_reached G a b he hne C hx))
      (arc_reached G a b he hne C hy)
  · simp [nodeLabel,hx,hy] at h
  · simp [nodeLabel,hx,hy] at h
  · have hc : cmin G.node x = cmin G.node y := by simpa [nodeLabel,hx,hy] using h
    have ho := orbit_simulation G.node (H).node (representative G a b C)
      (representative_step G a b he hne C) ((orbit_iff_cmin (hm_node_inj G) x y).mpr hc)
    simpa only [representative,if_neg hx,if_neg hy] using ho

def anchor : Fin (n+2) → Fin n := Fin.addCases id (fun y => if y=0 then b else a)

theorem anchor_orbit (x : Fin (n+2)) : Orbit (H).node x (old (anchor a b x)) := by
  induction x using Fin.addCases with
  | left x => simpa [anchor] using orbit_refl (H).node (old x)
  | right y => exact ⟨1,by simp [iterate,anchor]⟩

theorem anchor_label (x : Fin (n+2)) :
    nodeLabel G a b C x = nodeLabel G a b C (old (anchor a b x)) := by
  induction x using Fin.addCases with
  | left x => simp [anchor]
  | right y => fin_cases y <;> simp [anchor,nodeLabel,C.member_a,C.not_member_b]

theorem node_orbit_iff (x y : Fin (n+2)) :
    Orbit (H).node x y ↔ nodeLabel G a b C x = nodeLabel G a b C y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant (H).node (nodeLabel G a b C)
      (nodeLabel_invariant G a b he hne C) k x).symm
  · intro h
    have hc : nodeLabel G a b C (old (anchor a b x)) = nodeLabel G a b C (old (anchor a b y)) := by
      rw [←anchor_label G a b C x,←anchor_label G a b C y,h]
    exact orbit_trans (H).node (anchor_orbit G a b he hne x)
      (orbit_trans (H).node (old_orbit_of_label G a b he hne C _ _ hc)
        (orbit_symm (hm_node_inj H) (anchor_orbit G a b he hne y)))

#print axioms arc_iterate
#print axioms representative_step
#print axioms node_orbit_iff

end CPGVertexSplitOrbits
