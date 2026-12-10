import CofacialEdgeRotation

/-! Erase the last edge of a rotation system when both new darts have old
successors. The four boundary equations specify the actual node splice.
The erased map is constructed, and reinserting its edge recovers the input.
-/

set_option autoImplicit false

namespace CPGEdgeErasureRotation
open Complexity Complexity.Planar

variable {n : Nat}

structure Boundary (H : Hypermap (n+2)) where
  edge : Fin n → Fin n
  a : Fin n
  b : Fin n
  u : Fin n
  v : Fin n
  edge_old : ∀ x, H.edge (Fin.castAdd 2 x)=Fin.castAdd 2 (edge x)
  edge_fresh : ∀ y, H.edge (Fin.natAdd n y)=Fin.natAdd n (if y=0 then 1 else 0)
  node_a : H.node (Fin.castAdd 2 a)=Fin.natAdd n 0
  node_b : H.node (Fin.castAdd 2 b)=Fin.natAdd n 1
  node_zero : H.node (Fin.natAdd n 0)=Fin.castAdd 2 u
  node_one : H.node (Fin.natAdd n 1)=Fin.castAdd 2 v

variable (H : Hypermap (n+2)) (D : Boundary H)
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

theorem corners_ne : D.a ≠ D.b := by
  intro h
  have he := D.node_a.symm.trans (h ▸ D.node_b)
  have hv := congrArg (fun z : Fin (n+2) => z.val) he
  simp at hv

def nodeProjection : Fin (n+2) → Fin n := Fin.addCases id (fun y => if y=0 then D.u else D.v)
def faceProjection : Fin (n+2) → Fin n := Fin.addCases id (fun y => if y=0 then D.a else D.b)

def eraseMap : Hypermap n where
  edge := D.edge
  node x := nodeProjection H D (H.node (old x))
  face x := faceProjection H D (H.face (old x))
  edgeK x := by
    have hk : H.node (H.face (old (D.edge x)))=old x := by
      rw [←D.edge_old]
      exact H.edgeK (old x)
    generalize hy : H.face (old (D.edge x))=y
    rw [hy] at hk
    induction y using Fin.addCases with
    | left y =>
      simp only [faceProjection,Fin.addCases_left,id_eq]
      rw [hk]
      simp [nodeProjection]
    | right y =>
      fin_cases y
      · have hu : D.u=x := by
          have hk0 : H.node (fresh 0)=old x := by simpa using hk
          rw [D.node_zero] at hk0
          exact Fin.ext (congrArg (fun z : Fin (n+2) => z.val) hk0)
        simp [faceProjection,nodeProjection,D.node_a,hu]
      · have hv : D.v=x := by
          have hk1 : H.node (fresh 1)=old x := by simpa using hk
          rw [D.node_one] at hk1
          exact Fin.ext (congrArg (fun z : Fin (n+2) => z.val) hk1)
        simp [faceProjection,nodeProjection,D.node_b,hv]

theorem recover_node (x : Fin n) (ha : x ≠ D.a) (hb : x ≠ D.b) :
    old ((eraseMap H D).node x)=H.node (old x) := by
  change old (nodeProjection H D (H.node (old x)))=H.node (old x)
  generalize hy : H.node (old x)=y
  induction y using Fin.addCases with
  | left y => simp [nodeProjection]
  | right y =>
    fin_cases y
    · have hx := hm_node_inj H _ _ (hy.trans D.node_a.symm)
      exact False.elim (ha (Fin.ext (congrArg (fun z : Fin (n+2) => z.val) hx)))
    · have hx := hm_node_inj H _ _ (hy.trans D.node_b.symm)
      exact False.elim (hb (Fin.ext (congrArg (fun z : Fin (n+2) => z.val) hx)))

theorem eq_of_edge_node {m : Nat} (P Q : Hypermap m) (he : P.edge=Q.edge) (hn : P.node=Q.node) : P=Q := by
  have hf : P.face=Q.face := by
    funext z
    obtain ⟨x,hx⟩ := surj (hm_edge_inj Q) z
    apply hm_node_inj Q
    have hp := P.edgeK x
    have hq := Q.edgeK x
    rw [he,hn,hx] at hp
    rw [hx] at hq
    exact hp.trans hq.symm
  cases P
  cases Q
  cases he
  cases hn
  cases hf
  rfl

theorem reinsert_eq :
    CPGCofacialEdgeRotation.insertMap (eraseMap H D) D.a D.b (corners_ne H D)=H := by
  apply eq_of_edge_node
  · funext x
    induction x using Fin.addCases with
    | left x => simpa only [CPGCofacialEdgeRotation.edge_old,eraseMap] using (D.edge_old x).symm
    | right y => simpa only [CPGCofacialEdgeRotation.edge_fresh] using (D.edge_fresh y).symm
  · funext x
    induction x using Fin.addCases with
    | left x =>
      by_cases ha : x=D.a
      · simp [ha,D.node_a]
      · by_cases hb : x=D.b
        · simp [hb,Ne.symm (corners_ne H D),D.node_b]
        · simpa [ha,hb] using recover_node H D x ha hb
    | right y =>
      fin_cases y
      · simp [eraseMap,nodeProjection,D.node_a,D.node_zero]
      · simp [eraseMap,nodeProjection,D.node_b,D.node_one]

#print axioms eraseMap
#print axioms recover_node
#print axioms reinsert_eq

end CPGEdgeErasureRotation
