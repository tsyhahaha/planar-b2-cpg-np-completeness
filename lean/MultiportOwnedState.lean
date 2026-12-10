import MultiportCommonEnds
import MultiportRemainingPorts
import CorePortReplacement

/-! A finite-family replacement invariant. Ownership refers to a fixed
global vertex type, so replacing a node cannot alias an earlier patch. This
module states the data needed by iteration, without assuming its existence. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGMultiportBoundary CPGMultiportFaces

variable {U V : Type}
  (arity : U → Nat) (owner : V → U) (order : (v : U) → Equiv.Perm (Fin (arity v)))

structure Certificate {r : Nat} (v : U) (O : Equiv.Perm (Fin r)) where
  n : Nat
  e : Nat
  even : n=2*e
  map : Hypermap n
  ports : LeafPorts map r
  pairing : IsGraphEdge map.edge
  label : Fin n → V
  orbit : ∀ x y, Orbit map.node x y ↔ label x=label y
  owned : ∀ x, owner (label x)=v
  connected : ∀ x i, Reach map x (ports.dart i)
  faces : Nat
  route : FaceRoute map ports O faces
  budget : e+1 ≤ cycleCount map.node+faces

abbrev Patch (v : U) := Certificate owner v (order v)

structure State (done : Finset U) where
  n : Nat
  e : Nat
  even : n=2*e
  map : Hypermap n
  pairing : IsGraphEdge map.edge
  planar : map.Planar
  ends : Fin n → U ⊕ V
  orbit : ∀ x y, Orbit map.node x y ↔ ends x=ends y
  ports : (v : U) → v∉done → NodePorts map (arity v)
  port_order : ∀ v h, (ports v h).order=order v
  left_fresh : ∀ x v, ends x=Sum.inl v → v∉done
  port_spec : ∀ v h x, ends x=Sum.inl v ↔ ∃ i, (ports v h).dart i=x
  right_owned : ∀ x a, ends x=Sum.inr a → owner a∈done

namespace State
variable {arity owner order} {done : Finset U} (S : State arity owner order done)

theorem port_end (v : U) (hv : v∉done) (i : Fin (arity v)) :
    S.ends ((S.ports v hv).dart i)=Sum.inl v :=
  (S.port_spec v hv _).mpr ⟨i,rfl⟩

theorem disjoint (v w : U) (hv : v∉done) (hw : w∉done) (hne : v≠w)
    (i : Fin (arity v)) (j : Fin (arity w)) : (S.ports v hv).dart i≠(S.ports w hw).dart j := by
  intro h
  have hh := congrArg S.ends h
  rw [S.port_end,S.port_end] at hh
  exact hne (Sum.inl.inj hh)

theorem patch_fresh (v : U) (hv : v∉done) (D : Patch arity owner order v)
    (x : Fin S.n) (y : Fin D.n) : S.ends x≠Sum.inr (D.label y) := by
  intro h
  have hh := S.right_owned x (D.label y) h
  rw [D.owned] at hh
  exact hv hh

#print axioms port_end
#print axioms disjoint
#print axioms patch_fresh

end State
end CPGMultiportOwnedState
