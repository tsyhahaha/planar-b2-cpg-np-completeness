import MultiportGraph

/-! Exact replacement in a fixed global vertex type. Fresh patch labels need
only avoid the endpoints of untouched old nodes. This permits iteration while
keeping the original SAT-core vertex labels, without nested disjoint sums. -/

set_option autoImplicit false

namespace CPGMultiportCommonEnds
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGMultiportBoundary CPGMultiportSplice CPGMultiportNodeCounts CPGMultiportOrbits
open CPGMultiportFaces

variable {n m r : Nat} {V : Type} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)

def oldEnds (source : Fin n → V) (patch : Fin m → V) (x : Fin n) : V :=
  match A.index x with
  | none => source x
  | some i => patch (B.dart i)

def ends (source : Fin n → V) (patch : Fin m → V) : Fin (n+m) → V :=
  Fin.addCases (oldEnds G Q A B source patch) patch

theorem node_orbit_iff (source : Fin n → V) (patch : Fin m → V)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (hp : ∀ x y, Orbit Q.node x y ↔ patch x=patch y)
    (sep : ∀ x y, A.index x=none → source x≠patch y) (x y : Fin (n+m)) :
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
      cases hx : A.index x with
      | none =>
        cases hy : A.index y with
        | none => simp [nodeLabel,ends,oldEnds,hx,hy,hsc]
        | some j => simp [nodeLabel,ends,oldEnds,hx,hy,sep x (B.dart j) hx]
      | some i =>
        cases hy : A.index y with
        | none => simp [nodeLabel,ends,oldEnds,hx,hy,(sep y (B.dart i) hy).symm]
        | some j => simp [nodeLabel,ends,oldEnds,hx,hy,hpc]
    | right y =>
      cases hx : A.index x with
      | none => simp [nodeLabel,ends,oldEnds,hx,sep x y hx]
      | some i => simp [nodeLabel,ends,oldEnds,hx,hpc]
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      cases hy : A.index y with
      | none => simp [nodeLabel,ends,oldEnds,hy,(sep y x hy).symm]
      | some j => simp [nodeLabel,ends,oldEnds,hy,hpc]
    | right y => simp [nodeLabel,ends,hpc]

theorem planar {e q f : Nat} (G : Hypermap (2*e)) (Q : Hypermap (2*q))
    (A : NodePorts G r) (B : LeafPorts Q r)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge)
    (source : Fin (2*e) → V) (patch : Fin (2*q) → V)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (hp : ∀ x y, Orbit Q.node x y ↔ patch x=patch y)
    (sep : ∀ x y, A.index x=none → source x≠patch y)
    (connected : ∀ y, Reach Q y (B.dart A.root))
    (R : FaceRoute Q B A.order f) (budget : q+1≤cycleCount Q.node+f)
    (hg : G.Planar) : PlanarGraph
      (CPGHalfEdgeTable.edges (oldEnds G Q A B source patch)++CPGHalfEdgeTable.edges patch) := by
  apply CPGHalfEdgeTable.planar_sum (splice G Q A B he hq)
    (oldEnds G Q A B source patch) patch
    (CPGMultiportPlanarity.edge_pairing G Q A B he hq hG hQ)
  · exact node_orbit_iff G Q A B he hq source patch hs hp sep
  · exact CPGMultiportPlanarity.planar G Q A B he hq hG hQ connected R budget hg

#print axioms node_orbit_iff
#print axioms planar

end CPGMultiportCommonEnds
