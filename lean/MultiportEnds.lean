import MultiportOrbits

/-! Original endpoint labels for complete-node replacement. Only the selected
old incidences move to their matched patch leaves; all other endpoints retain
their original labels, in a disjoint sum with the patch vertex labels. -/

set_option autoImplicit false

namespace CPGMultiportEnds
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMultiportBoundary
open CPGMultiportSplice CPGMultiportNodeCounts CPGMultiportOrbits

variable {n m r : Nat} {V W : Type} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)

def oldEnds (ends : Fin n → V) (patch : Fin m → W) (x : Fin n) : V ⊕ W :=
  match A.index x with
  | none => .inl (ends x)
  | some i => .inr (patch (B.dart i))

def ends (source : Fin n → V) (patch : Fin m → W) : Fin (n+m) → V ⊕ W :=
  Fin.addCases (oldEnds G Q A B source patch) (fun y => .inr (patch y))

theorem node_orbit_iff_ends (source : Fin n → V) (patch : Fin m → W)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (hp : ∀ x y, Orbit Q.node x y ↔ patch x=patch y) (x y : Fin (n+m)) :
    Orbit (splice G Q A B he hq).node x y ↔ ends G Q A B source patch x=ends G Q A B source patch y := by
  have hsc (x y : Fin n) : cmin G.node x=cmin G.node y ↔ source x=source y :=
    (orbit_iff_cmin (hm_node_inj G) x y).symm.trans (hs x y)
  have hpc (x y : Fin m) : cmin Q.node x=cmin Q.node y ↔ patch x=patch y :=
    (orbit_iff_cmin (hm_node_inj Q) x y).symm.trans (hp x y)
  rw [node_orbit_iff_label]
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      cases hx : A.index x <;> cases hy : A.index y <;>
        simp [nodeLabel,ends,oldEnds,hx,hy,hsc,hpc]
    | right y => cases hx : A.index x <;> simp [nodeLabel,ends,oldEnds,hx,hpc]
  | right x =>
    induction y using Fin.addCases with
    | left y => cases hy : A.index y <;> simp [nodeLabel,ends,oldEnds,hy,hpc]
    | right y => simp [nodeLabel,ends,hpc]

#print axioms node_orbit_iff_ends

end CPGMultiportEnds
