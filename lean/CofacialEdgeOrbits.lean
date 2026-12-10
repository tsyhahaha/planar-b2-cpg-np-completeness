import CofacialEdgePlanarity

/-! Node orbits after the cofacial insertion. The old vertex orbits are
unchanged; each new half-edge belongs to its specified old corner vertex. -/

set_option autoImplicit false

namespace CPGCofacialEdgeOrbits
open Complexity Complexity.Planar CPGPlanarNodeOrbits
open CPGCofacialEdgeRotation CPGCofacialEdgePlanarity

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2

theorem old_node_step (x : Fin n) : Orbit (H).node (old x) (old (G.node x)) := by
  by_cases ha : x=a
  · exact ⟨2,by simp [iterate,ha]⟩
  · by_cases hb : x=b
    · exact ⟨2,by simp [iterate,hb,Ne.symm hne]⟩
    · exact ⟨1,by simp [iterate,ha,hb]⟩

theorem old_node_orbit {x y : Fin n} (h : Orbit G.node x y) : Orbit (H).node (old x) (old y) :=
  orbit_simulation G.node (H).node old (old_node_step G a b hne) h

theorem anchor_orbit (x : Fin (n+2)) : Orbit (H).node x (old (anchor G a b x)) := by
  induction x using Fin.addCases with
  | left x => simpa [anchor] using orbit_refl (H).node (old x)
  | right y => exact ⟨1,by simp [iterate,anchor]⟩

theorem node_orbit_iff (x y : Fin (n+2)) :
    Orbit (H).node x y ↔ nodeLabel G a b x=nodeLabel G a b y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (iterate_invariant (H).node (nodeLabel G a b) (nodeLabel_invariant G a b hne) k x).symm
  · intro h
    have hc : cmin G.node (anchor G a b x)=cmin G.node (anchor G a b y) := by
      simpa only [nodeLabel,Sum.inl.injEq] using h
    have ho := old_node_orbit G a b hne ((orbit_iff_cmin (hm_node_inj G) _ _).mpr hc)
    exact orbit_trans (H).node (anchor_orbit G a b hne x)
      (orbit_trans (H).node ho (orbit_symm (hm_node_inj H) (anchor_orbit G a b hne y)))

def ends {V : Type} (oldEnds : Fin n → V) : Fin (n+2) → V :=
  Fin.addCases oldEnds (fun y => oldEnds (if y=0 then a else b))

theorem ends_anchor {V : Type} (oldEnds : Fin n → V)
    (hs : ∀ x y, Orbit G.node x y ↔ oldEnds x=oldEnds y) (x : Fin (n+2)) :
    ends a b oldEnds x=oldEnds (anchor G a b x) := by
  induction x using Fin.addCases with
  | left x => simp [ends,anchor]
  | right y =>
    simp only [ends,anchor,Fin.addCases_right]
    exact (hs _ _).mp ⟨1,rfl⟩

theorem node_orbit_iff_ends {V : Type} (oldEnds : Fin n → V)
    (hs : ∀ x y, Orbit G.node x y ↔ oldEnds x=oldEnds y) (x y : Fin (n+2)) :
    Orbit (H).node x y ↔ ends a b oldEnds x=ends a b oldEnds y := by
  rw [node_orbit_iff,ends_anchor G a b oldEnds hs x,ends_anchor G a b oldEnds hs y]
  simp only [nodeLabel,Sum.inl.injEq]
  exact (orbit_iff_cmin (hm_node_inj G) _ _).symm.trans (hs _ _)

#print axioms old_node_orbit
#print axioms node_orbit_iff
#print axioms node_orbit_iff_ends

end CPGCofacialEdgeOrbits
