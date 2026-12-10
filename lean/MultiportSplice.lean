import MultiportBoundary

/-! Replace every dart of one source node by its corresponding leaf port of
a patch. Every original edge and every patch edge remains. Planarity requires
the boundary-face compatibility established in the count proof. -/

set_option autoImplicit false

namespace CPGMultiportSplice
open Complexity Complexity.Planar CPGMultiportBoundary

variable {n m r : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)

def edge : Fin (n+m) → Fin (n+m) := CPGPlanarBridgeRotation.edge G Q

def node : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun x => match A.index x with
    | none => Fin.castAdd m (G.node x)
    | some i => Fin.natAdd n (B.dart i))
  (fun y => match B.index y with
    | none => Fin.natAdd n (Q.node y)
    | some i => Fin.castAdd m (A.dart i))

def face : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun x => match A.index (G.edge x) with
    | none => Fin.castAdd m (G.face x)
    | some i => Fin.natAdd n (B.dart i))
  (fun y => match B.index (Q.edge y) with
    | none => Fin.natAdd n (Q.face y)
    | some i => Fin.castAdd m (A.dart i))

variable (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)

def splice (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge) : Hypermap (n+m) where
  edge := edge G Q
  node := node G Q A B
  face := face G Q A B
  edgeK := by
    intro x
    induction x using Fin.addCases with
    | left x =>
      simp only [edge,CPGPlanarBridgeRotation.edge,face,Fin.addCases_left,he x]
      cases hx : A.index x with
      | none => simp only [node,Fin.addCases_left,A.index_face_edge_none x hx,G.edgeK]
      | some i =>
        have hi := A.toPorts.dart_of_index hx
        simp only [node,Fin.addCases_right,B.toPorts.index_dart,hi]
    | right y =>
      simp only [edge,CPGPlanarBridgeRotation.edge,face,Fin.addCases_right,hq y]
      cases hy : B.index y with
      | none => simp only [node,Fin.addCases_right,B.index_face_edge_none y hy,Q.edgeK]
      | some i =>
        have hi := B.toPorts.dart_of_index hy
        simp only [node,Fin.addCases_left,A.toPorts.index_dart,hi]

local notation "H" => splice G Q A B he hq

@[simp] theorem edge_old (x : Fin n) : (H).edge (Fin.castAdd m x)=Fin.castAdd m (G.edge x) := by
  simp [splice,edge,CPGPlanarBridgeRotation.edge]
@[simp] theorem edge_fresh (y : Fin m) : (H).edge (Fin.natAdd n y)=Fin.natAdd n (Q.edge y) := by
  simp [splice,edge,CPGPlanarBridgeRotation.edge]
@[simp] theorem node_old (x : Fin n) : (H).node (Fin.castAdd m x)=
    match A.index x with
    | none => Fin.castAdd m (G.node x)
    | some i => Fin.natAdd n (B.dart i) := by simp [splice,node]
@[simp] theorem node_fresh (y : Fin m) : (H).node (Fin.natAdd n y)=
    match B.index y with
    | none => Fin.natAdd n (Q.node y)
    | some i => Fin.castAdd m (A.dart i) := by simp [splice,node]
@[simp] theorem face_old (x : Fin n) : (H).face (Fin.castAdd m x)=
    match A.index (G.edge x) with
    | none => Fin.castAdd m (G.face x)
    | some i => Fin.natAdd n (B.dart i) := by simp [splice,face]
@[simp] theorem face_fresh (y : Fin m) : (H).face (Fin.natAdd n y)=
    match B.index (Q.edge y) with
    | none => Fin.natAdd n (Q.face y)
    | some i => Fin.castAdd m (A.dart i) := by simp [splice,face]

#print axioms splice
#print axioms node_old
#print axioms face_fresh

end CPGMultiportSplice
