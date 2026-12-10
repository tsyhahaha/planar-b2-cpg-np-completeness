import PlanarMapTransfer

/-! Splice the degree-one vertex of a second rotation system into an existing
vertex. The graph edge pairing is unchanged on each summand; the node cycles
are spliced, and one face from each summand is joined. Planarity still requires
the Euler count bounds, proved separately. -/

set_option autoImplicit false

namespace CPGPlanarBridgeRotation
open Complexity Complexity.Planar CPGPlanarMapTransfer

variable {n m : Nat} (G : Hypermap n) (Q : Hypermap m) (a : Fin n) (b : Fin m)

def edge : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun x => Fin.castAdd m (G.edge x)) (fun y => Fin.natAdd n (Q.edge y))

def node : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun x => if G.node x = a then Fin.natAdd n b else Fin.castAdd m (G.node x))
    (fun y => if y = b then Fin.castAdd m a else Fin.natAdd n (Q.node y))

def face : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun x => if G.edge x = a then Fin.natAdd n b else Fin.castAdd m (G.face x))
    (fun y => if Q.edge y = b then Fin.castAdd m (G.face (G.edge a)) else Fin.natAdd n (Q.face y))

variable (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hb : Q.node b = b)

def splice : Hypermap (n+m) where
  edge := edge G Q
  node := node G Q a b
  face := face G Q a b
  edgeK := by
    intro x
    induction x using Fin.addCases with
    | left x =>
      simp only [edge,face,Fin.addCases_left]
      by_cases hx : x = a
      · subst x
        simp [node,he a]
      · simp [hx,node,G.edgeK,he x]
    | right y =>
      simp only [edge,face,Fin.addCases_right]
      by_cases hy : y = b
      · subst y
        simp [node,G.edgeK,hq b]
      · have hne : Q.face (Q.edge y) ≠ b := by
          intro h
          have := congrArg Q.node h
          rw [Q.edgeK,hb] at this
          exact hy this
        simp [hy,node,hne,Q.edgeK,hq y]

local notation "H" => splice G Q a b he hq hb
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

@[simp] theorem edge_old (x : Fin n) : (H).edge (old x) = old (G.edge x) := by
  simp [splice,edge]
@[simp] theorem edge_fresh (y : Fin m) : (H).edge (fresh y) = fresh (Q.edge y) := by
  simp [splice,edge]
@[simp] theorem node_old (x : Fin n) : (H).node (old x) =
    if G.node x = a then fresh b else old (G.node x) := by simp [splice,node]
@[simp] theorem node_fresh (y : Fin m) : (H).node (fresh y) =
    if y = b then old a else fresh (Q.node y) := by simp [splice,node]
@[simp] theorem face_old (x : Fin n) : (H).face (old x) =
    if G.edge x = a then fresh b else old (G.face x) := by simp [splice,face]
@[simp] theorem face_fresh (y : Fin m) : (H).face (fresh y) =
    if Q.edge y = b then old (G.face (G.edge a)) else fresh (Q.face y) := by simp [splice,face]

theorem old_steps (x y : Fin n) (hs : Linked.Step G x y) : Reach H (old x) (old y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (edge_old G Q a b he hq hb x))
  · by_cases h : G.node x = a
    · have h1 : (H).node (old x) = fresh b := by simp [h]
      have h2 : (H).node (fresh b) = old (G.node x) := by simp [h]
      exact reach_trans H (reach_step H (Or.inr (Or.inl h1)))
        (reach_step H (Or.inr (Or.inl h2)))
    · exact reach_step H (Or.inr (Or.inl (by simp [h])))
  · by_cases h : G.edge x = a
    · have h1 : (H).face (old x) = fresh b := by simp [h]
      have h2 : (H).face (fresh (Q.edge b)) = old (G.face x) := by
        have hx : G.edge a = x := by rw [←h,he]
        simp [hq b,hx]
      exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
        (reach_trans H (reach_step H (Or.inl (edge_fresh G Q a b he hq hb b)))
          (reach_step H (Or.inr (Or.inr h2))))
    · exact reach_step H (Or.inr (Or.inr (by simp [h])))

theorem fresh_steps (x y : Fin m) (hs : Linked.Step Q x y) : Reach H (fresh x) (fresh y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (edge_fresh G Q a b he hq hb x))
  · by_cases h : x = b
    · subst x
      rw [hb]
      exact reach_refl H _
    · exact reach_step H (Or.inr (Or.inl (by simp [h])))
  · by_cases h : Q.edge x = b
    · have hx : Q.face x = b := by
        apply hm_node_inj Q
        rw [hb]
        have heq : Q.edge b = x := by rw [←h,hq]
        rw [←heq,Q.edgeK]
      have h1 : (H).face (fresh x) = old (G.face (G.edge a)) := by simp [h]
      have h2 : (H).node (old (G.face (G.edge a))) = fresh (Q.face x) := by
        simp [G.edgeK,hx]
      exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
        (reach_step H (Or.inr (Or.inl h2)))
    · exact reach_step H (Or.inr (Or.inr (by simp [h])))

theorem fresh_reaches_old (connected : ∀ y, Reach Q y b) (y : Fin m) :
    Reach H (fresh y) (old a) := by
  have h1 := reach_simulation Q H fresh (fresh_steps G Q a b he hq hb) (connected y)
  have h2 : (H).node (fresh b) = old a := by simp
  exact reach_trans H h1 (reach_step H (Or.inr (Or.inl h2)))

theorem components_le (connected : ∀ y, Reach Q y b) : (H).componentCount ≤ G.componentCount := by
  apply componentCount_prefix_le G H (old_steps G Q a b he hq hb)
  intro x hx
  induction x using Fin.addCases with
  | left x => have := x.isLt; simp at hx; omega
  | right y => exact ⟨a,fresh_reaches_old G Q a b he hq hb connected y⟩

#print axioms splice
#print axioms old_steps
#print axioms fresh_steps
#print axioms components_le

end CPGPlanarBridgeRotation
