import MultiportNodeCounts

/-! Exact node orbits of complete-node replacement. Selected old darts join
their distinct patch leaf nodes; unselected old nodes and all patch nodes keep
their full original orbits. -/

set_option autoImplicit false

namespace CPGMultiportOrbits
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGMultiportBoundary CPGMultiportSplice CPGMultiportNodeCounts

variable {n m r : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
local notation "H" => splice G Q A B he hq
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

theorem fresh_node_step (y : Fin m) : Orbit (H).node (fresh y) (fresh (Q.node y)) := by
  cases hy : B.index y with
  | none => exact ⟨1,by simp [iterate,hy]⟩
  | some i =>
    have hi := B.toPorts.dart_of_index hy
    rw [←hi,B.leaf]
    exact orbit_refl _ _

theorem fresh_node_orbit {x y : Fin m} (h : Orbit Q.node x y) :
    Orbit (H).node (fresh x) (fresh y) :=
  orbit_simulation Q.node (H).node fresh (fresh_node_step G Q A B he hq) h

theorem old_node_iterate (k : Nat) (x : Fin n) (hx : A.index x=none) :
    iterate (H).node k (old x)=old (iterate G.node k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterate,node_old,hx]
    exact ih (G.node x) ((A.index_node_none x).mpr hx)

theorem old_node_orbit {x y : Fin n} (hx : A.index x=none) (h : Orbit G.node x y) :
    Orbit (H).node (old x) (old y) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,(old_node_iterate G Q A B he hq k x hx).trans (congrArg old hk)⟩

theorem old_port (i : Fin r) : Orbit (H).node (old (A.dart i)) (fresh (B.dart i)) :=
  ⟨1,by simp [iterate,A.toPorts.index_dart]⟩

theorem fresh_port (i : Fin r) : Orbit (H).node (fresh (B.dart i)) (old (A.dart i)) :=
  ⟨1,by simp [iterate,B.toPorts.index_dart]⟩

theorem orbit_of_label_eq (x y : Fin (n+m))
    (h : nodeLabel G Q A B x=nodeLabel G Q A B y) : Orbit (H).node x y := by
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      cases hx : A.index x with
      | none =>
        cases hy : A.index y with
        | none =>
          have hc : cmin G.node x=cmin G.node y := by simpa [nodeLabel,hx,hy] using h
          exact old_node_orbit G Q A B he hq hx ((orbit_iff_cmin (hm_node_inj G) x y).mpr hc)
        | some j => simp [nodeLabel,hx,hy] at h
      | some i =>
        cases hy : A.index y with
        | none => simp [nodeLabel,hx,hy] at h
        | some j =>
          have hc : cmin Q.node (B.dart i)=cmin Q.node (B.dart j) := by
            simpa [nodeLabel,hx,hy] using h
          have ho := fresh_node_orbit G Q A B he hq ((orbit_iff_cmin (hm_node_inj Q) _ _).mpr hc)
          rw [←A.toPorts.dart_of_index hx,←A.toPorts.dart_of_index hy]
          exact orbit_trans (H).node (old_port G Q A B he hq i)
            (orbit_trans (H).node ho (fresh_port G Q A B he hq j))
    | right y =>
      cases hx : A.index x with
      | none => simp [nodeLabel,hx] at h
      | some i =>
        have hc : cmin Q.node (B.dart i)=cmin Q.node y := by simpa [nodeLabel,hx] using h
        rw [←A.toPorts.dart_of_index hx]
        exact orbit_trans (H).node (old_port G Q A B he hq i)
          (fresh_node_orbit G Q A B he hq ((orbit_iff_cmin (hm_node_inj Q) _ _).mpr hc))
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      cases hy : A.index y with
      | none => simp [nodeLabel,hy] at h
      | some j =>
        have hc : cmin Q.node x=cmin Q.node (B.dart j) := by simpa [nodeLabel,hy] using h
        rw [←A.toPorts.dart_of_index hy]
        exact orbit_trans (H).node
          (fresh_node_orbit G Q A B he hq ((orbit_iff_cmin (hm_node_inj Q) _ _).mpr hc))
          (fresh_port G Q A B he hq j)
    | right y =>
      have hc : cmin Q.node x=cmin Q.node y := by simpa [nodeLabel] using h
      exact fresh_node_orbit G Q A B he hq ((orbit_iff_cmin (hm_node_inj Q) _ _).mpr hc)

theorem node_orbit_iff_label (x y : Fin (n+m)) :
    Orbit (H).node x y ↔ nodeLabel G Q A B x=nodeLabel G Q A B y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant (H).node (nodeLabel G Q A B)
      (CPGMultiportNodeCounts.label_step G Q A B he hq) k x).symm
  · exact orbit_of_label_eq G Q A B he hq x y

#print axioms old_node_orbit
#print axioms fresh_node_orbit
#print axioms node_orbit_iff_label

end CPGMultiportOrbits
