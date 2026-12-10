import PlanarMapTransfer

/-! Split one cyclic node at two distinct cuts and add an edge between the
resulting nodes. Edge and face steps are explicit; planarity and the exact
node partition are established in the following modules. -/

set_option autoImplicit false

namespace CPGVertexSplitRotation
open Complexity Complexity.Planar CPGPlanarMapTransfer

variable {n : Nat} (G : Hypermap n) (a b : Fin n)

def edge : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => Fin.castAdd 2 (G.edge x))
    (fun y => Fin.natAdd n (if y = 0 then 1 else 0))
def node : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => if G.node x = a then Fin.natAdd n 0
    else if G.node x = b then Fin.natAdd n 1 else Fin.castAdd 2 (G.node x))
    (fun y => Fin.castAdd 2 (if y = 0 then b else a))
def face : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => if G.edge x = a then Fin.natAdd n 1
    else if G.edge x = b then Fin.natAdd n 0 else Fin.castAdd 2 (G.face x))
    (fun y => Fin.castAdd 2 (G.face (G.edge (if y = 0 then b else a))))

variable (he : Function.Involutive G.edge) (hne : a ≠ b)

def splitMap (he : Function.Involutive G.edge) (hne : a ≠ b) : Hypermap (n+2) where
  edge := edge G
  node := node G a b
  face := face G a b
  edgeK := by
    intro x
    induction x using Fin.addCases with
    | left x =>
      simp only [edge,face,Fin.addCases_left,he x]
      by_cases ha : x = a <;> by_cases hb : x = b
      all_goals simp_all [node,G.edgeK]
    | right y =>
      fin_cases y <;> simp [edge,node,face,G.edgeK,Ne.symm hne]

local notation "H" => splitMap G a b he hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

@[simp] theorem edge_old (x : Fin n) : (H).edge (old x) = old (G.edge x) := by simp [splitMap,edge]
@[simp] theorem edge_fresh (y : Fin 2) : (H).edge (fresh y) = fresh (if y=0 then 1 else 0) := by
  simp [splitMap,edge]
@[simp] theorem node_old (x : Fin n) : (H).node (old x) =
    if G.node x = a then fresh 0 else if G.node x = b then fresh 1 else old (G.node x) := by
  simp [splitMap,node]
@[simp] theorem node_fresh (y : Fin 2) : (H).node (fresh y) = old (if y=0 then b else a) := by
  simp [splitMap,node]
@[simp] theorem face_old (x : Fin n) : (H).face (old x) =
    if G.edge x = a then fresh 1 else if G.edge x = b then fresh 0 else old (G.face x) := by
  simp [splitMap,face]
@[simp] theorem face_fresh (y : Fin 2) : (H).face (fresh y) =
    old (G.face (G.edge (if y=0 then b else a))) := by simp [splitMap,face]

theorem old_steps (x y : Fin n) (hs : Linked.Step G x y) : Reach H (old x) (old y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (by simp))
  · by_cases ha : G.node x = a
    · exact reach_trans H (reach_step H (Or.inr (Or.inl (by simp [ha]))))
        (reach_trans H (reach_step H (Or.inl (edge_fresh G a b he hne 0)))
          (reach_step H (Or.inr (Or.inl (by simp [ha])))))
    · by_cases hb : G.node x = b
      · exact reach_trans H (reach_step H (Or.inr (Or.inl (by simp [hb,Ne.symm hne]))))
          (reach_trans H (reach_step H (Or.inl (edge_fresh G a b he hne 1)))
            (reach_step H (Or.inr (Or.inl (by simp [hb])))))
      · exact reach_step H (Or.inr (Or.inl (by simp [ha,hb])))
  · by_cases ha : G.edge x = a
    · have hx : G.edge a = x := by rw [←ha,he]
      have h1 : (H).face (old x) = fresh 1 := by simp [ha]
      have h2 : (H).face (fresh 1) = old (G.face x) := by simp [hx]
      exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
        (reach_step H (Or.inr (Or.inr h2)))
    · by_cases hb : G.edge x = b
      · have hx : G.edge b = x := by rw [←hb,he]
        have h1 : (H).face (old x) = fresh 0 := by simp [hb,Ne.symm hne]
        have h2 : (H).face (fresh 0) = old (G.face x) := by simp [hx]
        exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
          (reach_step H (Or.inr (Or.inr h2)))
      · exact reach_step H (Or.inr (Or.inr (by simp [ha,hb])))

theorem components_le : (H).componentCount ≤ G.componentCount := by
  apply componentCount_prefix_le G H (old_steps G a b he hne)
  intro x hx
  induction x using Fin.addCases with
  | left x => have := x.isLt; simp at hx; omega
  | right y =>
    refine ⟨if y=0 then b else a,?_⟩
    exact reach_step H (Or.inr (Or.inl (node_fresh G a b he hne y)))

#print axioms splitMap
#print axioms old_steps
#print axioms components_le

end CPGVertexSplitRotation
