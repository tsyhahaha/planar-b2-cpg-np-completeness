import PlanarVertexSplit

/-! Ordinary vertex walks in an actual edge list induce hypermap reachability
when node orbits realize that list's exact endpoints. This supplies an
embedding-independent alternative-path premise for edge erasure.
-/

set_option autoImplicit false

namespace CPGEdgeListWalk
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits CPGPlanarVertexSplit

abbrev Walk {V : Type} (es : List (V × V)) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => (u,v) ∈ es ∨ (v,u) ∈ es)

theorem node_orbit_reach {n : Nat} (G : Hypermap n) {x y : Fin n} (h : Orbit G.node x y) : Reach G x y := by
  obtain ⟨k,rfl⟩ := h
  induction k generalizing x with
  | zero => exact reach_refl G x
  | succ k ih =>
    exact reach_trans G (reach_step G (Or.inr (Or.inl rfl))) (ih (x:=G.node x))

variable {V : Type} (es : List (V × V)) (G : Hypermap (2*es.length)) (hp : IsGraphEdge G.edge)
include hp

theorem edge_witness {u v : V} (he : (u,v) ∈ es) :
    ∃ x y : Fin (2*es.length), endOf es x=u ∧ endOf es y=v ∧ Reach G x y := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp he
  let x : Fin (2*es.length) := ⟨2*i,by omega⟩
  let y : Fin (2*es.length) := ⟨2*i+1,by omega⟩
  have hedge : G.edge x=y := by
    apply Fin.ext
    simpa only [x,y,Nat.mul_mod_right,show Nat.beq 0 0=true by decide,Bool.cond_true] using hp x
  refine ⟨x,y,?_,?_,reach_step G (Or.inl hedge)⟩
  · simp [x,endOf,he]
  · simp [y,endOf,show (2*i+1)/2=i by omega,show Nat.beq 1 0=false by decide,he]

theorem adjacent_witness {u v : V} (he : (u,v) ∈ es ∨ (v,u) ∈ es) :
    ∃ x y : Fin (2*es.length), endOf es x=u ∧ endOf es y=v ∧ Reach G x y := by
  rcases he with h|h
  · exact edge_witness es G hp h
  · obtain ⟨x,y,hx,hy,hr⟩ := edge_witness es G hp h
    exact ⟨y,x,hy,hx,reach_symm G hr⟩

theorem walk_reach (hn : ∀ x y, Orbit G.node x y ↔ endOf es x=endOf es y)
    {u v : V} (h : Walk es u v) :
    ∀ x y, endOf es x=u → endOf es y=v → Reach G x y := by
  induction h with
  | refl =>
    intro x y hx hy
    exact node_orbit_reach G ((hn x y).mpr (hx.trans hy.symm))
  | @tail b c hpre hbc ih =>
    intro x y hx hy
    obtain ⟨db,dc,hb,hc,hr⟩ := adjacent_witness es G hp hbc
    exact reach_trans G (ih x db hx hb)
      (reach_trans G hr (node_orbit_reach G ((hn dc y).mpr (hc.trans hy.symm))))

#print axioms node_orbit_reach
#print axioms edge_witness
#print axioms walk_reach

end CPGEdgeListWalk
