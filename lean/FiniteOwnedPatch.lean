import MultiportOwnedState

/-! Transfer a finite checked rotation certificate to injective original
vertex labels. Only the embedding witness is transported. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState.Certificate
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGMultiportBoundary CPGMultiportFaces

def ofFinite {U V : Type} {r e k f : Nat}
    (owner : V → U) (v : U) (O : Equiv.Perm (Fin r))
    (Q : Hypermap (2*e)) (B : LeafPorts Q r) (pairing : IsGraphEdge Q.edge)
    (EN : Fin (2*e) → Fin k) (horbit : ∀ x y, Orbit Q.node x y ↔ EN x=EN y)
    (label : Fin k → V) (hi : Function.Injective label) (ho : ∀ x, owner (label x)=v)
    (connected : ∀ x i, Reach Q x (B.dart i))
    (route : FaceRoute Q B O f) (budget : e+1 ≤ cycleCount Q.node+f) : Certificate owner v O where
  n := 2*e
  e := e
  even := rfl
  map := Q
  ports := B
  pairing := pairing
  label x := label (EN x)
  orbit x y := (horbit x y).trans hi.eq_iff.symm
  owned x := ho (EN x)
  connected := connected
  faces := f
  route := route
  budget := budget

#print axioms ofFinite

end CPGMultiportOwnedState.Certificate
