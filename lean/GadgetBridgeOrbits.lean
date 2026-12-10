import GadgetBridgePlanarity
import PlanarNodeOrbits

/-! The Euler-valid splice has exactly the intended node orbits: old vertex
orbits, with the bridge leaf merged into the chosen one, and the 52 distinct
vertices of the fresh gadget. -/

set_option autoImplicit false

namespace CPGGadgetBridgeOrbits
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarBridgeRotation
open CPGGadgetBridgePlanarity

theorem gadget_node_iff (x y : Fin 274) :
    Orbit CPGGadgetBridgeMap.map.node x y ↔ CPGGadgetBridgeMap.EN x.val = CPGGadgetBridgeMap.EN y.val := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant CPGGadgetBridgeMap.map.node
      (fun d => CPGGadgetBridgeMap.EN d.val) CPGGadgetBridgeMap.node_label k x).symm
  · intro h
    have hx := CPGGadgetBridgeMap.node_from_root x
    have hy := CPGGadgetBridgeMap.node_from_root y
    have hr : CPGGadgetBridgeMap.vertexRoot ⟨CPGGadgetBridgeMap.EN x.val,CPGGadgetBridgeMap.vertex_bound x⟩ =
        CPGGadgetBridgeMap.vertexRoot ⟨CPGGadgetBridgeMap.EN y.val,CPGGadgetBridgeMap.vertex_bound y⟩ :=
      congrArg CPGGadgetBridgeMap.vertexRoot (Fin.ext h)
    rw [hr] at hx
    exact orbit_trans CPGGadgetBridgeMap.map.node
      (orbit_symm (hm_node_inj CPGGadgetBridgeMap.map) ⟨_,hx⟩) ⟨_,hy⟩

theorem node_orbit_iff {n : Nat} (G : Hypermap n) (a : Fin n) (he : Function.Involutive G.edge)
    (x y : Fin (n+274)) : Orbit (extension G a he).node x y ↔ nodeLabel G a x = nodeLabel G a y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant (extension G a he).node (nodeLabel G a)
      (nodeLabel_invariant G a he) k x).symm
  · intro h
    induction x using Fin.addCases with
    | left x =>
      induction y using Fin.addCases with
      | left y =>
        have hc : cmin G.node x = cmin G.node y := by simpa [nodeLabel] using h
        exact old_node_orbit G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
          ((orbit_iff_cmin (hm_node_inj G) x y).mpr hc)
      | right y =>
        by_cases hy : y = 0
        · subst y
          have hc : cmin G.node x = cmin G.node a := by simpa [nodeLabel] using h
          exact orbit_trans (extension G a he).node
            (old_node_orbit G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
              ((orbit_iff_cmin (hm_node_inj G) x a).mpr hc))
            (old_to_fresh_leaf G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf)
        · simp [nodeLabel,hy] at h
    | right x =>
      induction y using Fin.addCases with
      | left y =>
        by_cases hx : x = 0
        · subst x
          have hc : cmin G.node a = cmin G.node y := by simpa [nodeLabel] using h
          exact orbit_trans (extension G a he).node
            (fresh_leaf_to_old G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf)
            (old_node_orbit G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
              ((orbit_iff_cmin (hm_node_inj G) a y).mpr hc))
        · simp [nodeLabel,hx] at h
      | right y =>
        by_cases hx : x = 0 <;> by_cases hy : y = 0
        · subst x; subst y; exact orbit_refl _ _
        · simp [nodeLabel,hx,hy] at h
        · simp [nodeLabel,hx,hy] at h
        · have hc : CPGGadgetBridgeMap.EN x.val = CPGGadgetBridgeMap.EN y.val := by
            simpa [nodeLabel,hx,hy] using h
          exact fresh_node_orbit G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
            ((gadget_node_iff x y).mpr hc)

#print axioms gadget_node_iff
#print axioms node_orbit_iff

end CPGGadgetBridgeOrbits
