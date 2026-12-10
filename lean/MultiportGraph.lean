import MultiportPlanarity
import MultiportEnds
import HalfEdgeTable

/-! The exact edge list of multiport replacement is planar. Original edges
are retargeted only at the selected incidences; every patch edge is appended,
and no old or patch edge is dropped or identified. -/

set_option autoImplicit false

namespace CPGMultiportGraph
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGMultiportBoundary CPGMultiportSplice CPGMultiportFaces CPGMultiportEnds

def edges {e q r : Nat} {V W : Type} (G : Hypermap (2*e)) (Q : Hypermap (2*q))
    (A : NodePorts G r) (B : LeafPorts Q r)
    (source : Fin (2*e) → V) (patch : Fin (2*q) → W) : List ((V ⊕ W) × (V ⊕ W)) :=
  CPGHalfEdgeTable.edges (oldEnds G Q A B source patch) ++
    (CPGHalfEdgeTable.edges patch).map (fun p => (Sum.inr p.1,Sum.inr p.2))

theorem planar {e q r f : Nat} {V W : Type} (G : Hypermap (2*e)) (Q : Hypermap (2*q))
    (A : NodePorts G r) (B : LeafPorts Q r)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge)
    (source : Fin (2*e) → V) (patch : Fin (2*q) → W)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (hp : ∀ x y, Orbit Q.node x y ↔ patch x=patch y)
    (connected : ∀ y, Reach Q y (B.dart A.root))
    (R : FaceRoute Q B A.order f) (budget : q+1≤cycleCount Q.node+f)
    (hg : G.Planar) : PlanarGraph (edges G Q A B source patch) := by
  unfold edges
  rw [←CPGHalfEdgeTable.map_edges]
  apply CPGHalfEdgeTable.planar_sum (splice G Q A B he hq)
    (oldEnds G Q A B source patch) (Sum.inr ∘ patch)
    (CPGMultiportPlanarity.edge_pairing G Q A B he hq hG hQ)
  · exact node_orbit_iff_ends G Q A B he hq source patch hs hp
  · exact CPGMultiportPlanarity.planar G Q A B he hq hG hQ connected R budget hg

#print axioms planar

end CPGMultiportGraph
