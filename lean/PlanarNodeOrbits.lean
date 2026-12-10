import PlanarBridgeRotation

/-! Node orbits for the actual splice, separate from the Euler count proof. -/

set_option autoImplicit false

namespace CPGPlanarNodeOrbits
open Complexity Complexity.Planar CPGPlanarBridgeRotation

def Orbit {α : Type} (p : α → α) (x y : α) : Prop := ∃ k, iterate p k x = y

theorem orbit_refl {α : Type} (p : α → α) (x : α) : Orbit p x x := ⟨0,rfl⟩

theorem orbit_trans {α : Type} (p : α → α) {x y z : α}
    (h : Orbit p x y) (h' : Orbit p y z) : Orbit p x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k+l,by rw [iterate_add,hk,hl]⟩

theorem orbit_symm {n : Nat} {p : Fin n → Fin n} (hp : Function.Injective p)
    {x y : Fin n} (h : Orbit p x y) : Orbit p y x := by
  obtain ⟨k,rfl⟩ := h
  exact back hp k x

theorem orbit_simulation {α β : Type} (p : α → α) (q : β → β) (i : α → β)
    (hstep : ∀ x, Orbit q (i x) (i (p x))) {x y : α} (h : Orbit p x y) :
    Orbit q (i x) (i y) := by
  obtain ⟨k,rfl⟩ := h
  induction k generalizing x with
  | zero => exact orbit_refl q _
  | succ k ih => exact orbit_trans q (hstep x) (ih (x := p x))

theorem orbit_iff_cmin {n : Nat} {p : Fin n → Fin n} (hp : Function.Injective p) (x y : Fin n) :
    Orbit p x y ↔ cmin p x = cmin p y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (cmin_iterate hp x k).symm
  · intro h
    obtain ⟨k,_,hk⟩ := cmin_mem (p := p) x
    obtain ⟨l,hl⟩ := from_cmin hp y
    exact ⟨k+l,by rw [iterate_add,hk,h,hl]⟩

variable {n m : Nat} (G : Hypermap n) (Q : Hypermap m) (a : Fin n) (b : Fin m)
    (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge) (hb : Q.node b = b)

local notation "H" => splice G Q a b he hq hb
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

theorem old_node_step (x : Fin n) : Orbit (H).node (old x) (old (G.node x)) := by
  by_cases h : G.node x = a
  · exact ⟨2,by simp [iterate,h]⟩
  · exact ⟨1,by simp [iterate,h]⟩

theorem fresh_node_step (y : Fin m) : Orbit (H).node (fresh y) (fresh (Q.node y)) := by
  by_cases h : y = b
  · subst y
    rw [hb]
    exact orbit_refl _ _
  · exact ⟨1,by simp [iterate,h]⟩

theorem old_node_orbit {x y : Fin n} (h : Orbit G.node x y) : Orbit (H).node (old x) (old y) :=
  orbit_simulation G.node (H).node old (old_node_step G Q a b he hq hb) h

theorem fresh_node_orbit {x y : Fin m} (h : Orbit Q.node x y) : Orbit (H).node (fresh x) (fresh y) :=
  orbit_simulation Q.node (H).node fresh (fresh_node_step G Q a b he hq hb) h

theorem fresh_leaf_to_old : Orbit (H).node (fresh b) (old a) := ⟨1,by simp [iterate]⟩

theorem old_to_fresh_leaf : Orbit (H).node (old a) (fresh b) :=
  orbit_symm (hm_node_inj H) (fresh_leaf_to_old G Q a b he hq hb)

#print axioms orbit_iff_cmin
#print axioms old_node_orbit
#print axioms fresh_node_orbit
#print axioms old_to_fresh_leaf

end CPGPlanarNodeOrbits
