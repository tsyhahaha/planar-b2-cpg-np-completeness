import PlanarMapTransfer

/-! Insert an edge at two distinct corners. The node cycles keep their old
darts and gain one new dart at each corner. If the corners lie on one face,
the face splits; the same-face premise is used in the following Euler proof.
-/

set_option autoImplicit false

namespace CPGCofacialEdgeRotation
open Complexity Complexity.Planar CPGPlanarMapTransfer

variable {n : Nat} (G : Hypermap n) (a b : Fin n)

def edge : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => Fin.castAdd 2 (G.edge x))
    (fun y => Fin.natAdd n (if y=0 then 1 else 0))
def node : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => if x=a then Fin.natAdd n 0
    else if x=b then Fin.natAdd n 1 else Fin.castAdd 2 (G.node x))
    (fun y => Fin.castAdd 2 (G.node (if y=0 then a else b)))
def face : Fin (n+2) → Fin (n+2) :=
  Fin.addCases (fun x => if G.face x=a then Fin.natAdd n 0
    else if G.face x=b then Fin.natAdd n 1 else Fin.castAdd 2 (G.face x))
    (fun y => Fin.castAdd 2 (if y=0 then b else a))

def insertMap (hne : a ≠ b) : Hypermap (n+2) where
  edge := edge G
  node := node G a b
  face := face G a b
  edgeK := by
    intro x
    induction x using Fin.addCases with
    | left x =>
      simp only [edge,face,Fin.addCases_left]
      by_cases ha : G.face (G.edge x)=a
      · have hn : G.node a=x := by rw [←ha,G.edgeK]
        simp [ha,node,hn]
      · by_cases hb : G.face (G.edge x)=b
        · have hn : G.node b=x := by rw [←hb,G.edgeK]
          simp [ha,hb,node,Ne.symm hne,hn]
        · simp [ha,hb,node,G.edgeK]
    | right y =>
      fin_cases y <;> simp [edge,face,node,Ne.symm hne]

variable (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

@[simp] theorem edge_old (x : Fin n) : (H).edge (old x)=old (G.edge x) := by simp [insertMap,edge]
@[simp] theorem edge_fresh (y : Fin 2) : (H).edge (fresh y)=fresh (if y=0 then 1 else 0) := by
  simp [insertMap,edge]
@[simp] theorem node_old (x : Fin n) : (H).node (old x)=
    if x=a then fresh 0 else if x=b then fresh 1 else old (G.node x) := by simp [insertMap,node]
@[simp] theorem node_fresh (y : Fin 2) : (H).node (fresh y)=old (G.node (if y=0 then a else b)) := by
  simp [insertMap,node]
@[simp] theorem face_old (x : Fin n) : (H).face (old x)=
    if G.face x=a then fresh 0 else if G.face x=b then fresh 1 else old (G.face x) := by
  simp [insertMap,face]
@[simp] theorem face_fresh (y : Fin 2) : (H).face (fresh y)=old (if y=0 then b else a) := by
  simp [insertMap,face]

theorem old_steps (x y : Fin n) (hs : Linked.Step G x y) : Reach H (old x) (old y) := by
  rcases hs with h|h|h <;> subst y
  · exact reach_step H (Or.inl (by simp))
  · by_cases ha : x=a
    · have h1 : (H).node (old x)=fresh 0 := by simp [ha]
      have h2 : (H).node (fresh 0)=old (G.node x) := by simp [ha]
      exact reach_trans H (reach_step H (Or.inr (Or.inl h1))) (reach_step H (Or.inr (Or.inl h2)))
    · by_cases hb : x=b
      · have h1 : (H).node (old x)=fresh 1 := by simp [hb,Ne.symm hne]
        have h2 : (H).node (fresh 1)=old (G.node x) := by simp [hb]
        exact reach_trans H (reach_step H (Or.inr (Or.inl h1))) (reach_step H (Or.inr (Or.inl h2)))
      · exact reach_step H (Or.inr (Or.inl (by simp [ha,hb])))
  · by_cases ha : G.face x=a
    · have h1 : (H).face (old x)=fresh 0 := by simp [ha]
      have h3 : (H).face (fresh 1)=old (G.face x) := by simp [ha]
      exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
        (reach_trans H (reach_step H (Or.inl (edge_fresh G a b hne 0)))
          (reach_step H (Or.inr (Or.inr h3))))
    · by_cases hb : G.face x=b
      · have h1 : (H).face (old x)=fresh 1 := by simp [hb,Ne.symm hne]
        have h3 : (H).face (fresh 0)=old (G.face x) := by simp [hb]
        exact reach_trans H (reach_step H (Or.inr (Or.inr h1)))
          (reach_trans H (reach_step H (Or.inl (edge_fresh G a b hne 1)))
            (reach_step H (Or.inr (Or.inr h3))))
      · exact reach_step H (Or.inr (Or.inr (by simp [ha,hb])))

theorem components_le : (H).componentCount ≤ G.componentCount := by
  apply componentCount_prefix_le G H (old_steps G a b hne)
  intro x hx
  induction x using Fin.addCases with
  | left x => have := x.isLt; simp at hx; omega
  | right y =>
    exact ⟨G.node (if y=0 then a else b),reach_step H (Or.inr (Or.inl (node_fresh G a b hne y)))⟩

#print axioms insertMap
#print axioms old_steps
#print axioms components_le

end CPGCofacialEdgeRotation
