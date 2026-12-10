import PlanarNodeOrbits

/-! Exact port interfaces for replacing one node by a connected patch. Port
lookups are partial inverses, and the full node permutation is retained. -/

set_option autoImplicit false

namespace CPGMultiportBoundary
open Complexity Complexity.Planar CPGPlanarNodeOrbits

structure Ports (n r : Nat) where
  dart : Fin r → Fin n
  index : Fin n → Option (Fin r)
  index_spec : ∀ x i, index x=some i ↔ dart i=x

namespace Ports
variable {n r : Nat} (A : Ports n r)

@[simp] theorem index_dart (i : Fin r) : A.index (A.dart i)=some i :=
  (A.index_spec _ i).mpr rfl

theorem dart_of_index {x : Fin n} {i : Fin r} (h : A.index x=some i) : A.dart i=x :=
  (A.index_spec x i).mp h

theorem injective : Function.Injective A.dart := by
  intro i j h
  have hh := congrArg A.index h
  simpa only [A.index_dart,Option.some.injEq] using hh

end Ports

structure NodePorts {n : Nat} (G : Hypermap n) (r : Nat) extends Ports n r where
  order : Equiv.Perm (Fin r)
  root : Fin r
  same : ∀ i, Orbit G.node (dart root) (dart i)
  rotate : ∀ x, index (G.node x)=(index x).map order

namespace NodePorts
variable {n r : Nat} {G : Hypermap n} (A : NodePorts G r)

theorem node_dart (i : Fin r) : G.node (A.dart i)=A.dart (A.order i) := by
  apply Eq.symm
  apply A.toPorts.dart_of_index
  rw [A.rotate,A.toPorts.index_dart]
  rfl

theorem index_node_none (x : Fin n) : A.index (G.node x)=none ↔ A.index x=none := by
  rw [A.rotate]
  cases A.index x <;> simp

theorem index_face_edge_none (x : Fin n) (h : A.index x=none) :
    A.index (G.face (G.edge x))=none :=
  (A.index_node_none _).mp (by rw [G.edgeK]; exact h)

end NodePorts

structure LeafPorts {n : Nat} (Q : Hypermap n) (r : Nat) extends Ports n r where
  leaf : ∀ i, Q.node (dart i)=dart i

namespace LeafPorts
variable {n r : Nat} {Q : Hypermap n} (B : LeafPorts Q r)

theorem index_node (x : Fin n) : B.index (Q.node x)=B.index x := by
  cases hx : B.index x with
  | some i =>
    have h := B.toPorts.dart_of_index hx
    rw [←h,B.leaf,B.toPorts.index_dart]
  | none =>
    cases hy : B.index (Q.node x) with
    | none => rfl
    | some i =>
      have he : B.dart i=x := hm_node_inj Q _ _ ((B.leaf i).trans (B.toPorts.dart_of_index hy))
      have hi := B.toPorts.index_dart i
      rw [he,hx] at hi
      contradiction

theorem index_face_edge_none (x : Fin n) (h : B.index x=none) :
    B.index (Q.face (Q.edge x))=none := by
  rw [←B.index_node,Q.edgeK,h]

end LeafPorts

#print axioms NodePorts.node_dart
#print axioms LeafPorts.index_node

end CPGMultiportBoundary
