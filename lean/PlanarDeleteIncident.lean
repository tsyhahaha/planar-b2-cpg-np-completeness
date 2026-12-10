import EdgeErasurePlanarity
import PlanarDeleteNonbridge

/-! Remove a non-loop edge whose endpoints each have a surviving incident
edge. No path between the endpoints is required: bridge edges are included. -/

set_option autoImplicit false

namespace CPGPlanarDeleteIncident
open Complexity Complexity.Planar CPGPlanarNodeOrbits
open CPGPlanarVertexSplit CPGPlanarEdgeErasure CPGEdgeErasureRotation CPGEdgeErasureBoundary
open CPGPlanarDeleteNonbridge

theorem erased_planar {e : Nat} (H : Hypermap (2*e+2)) (D : Boundary H)
    (hp : IsGraphEdge (eraseMap H D).edge) (hg : H.Planar) : (eraseMap H D).Planar := by
  apply CPGEdgeErasurePlanarity.planar_of_inserted_planar _ D.a D.b (corners_ne H D) hp
  simpa only [reinsert_eq H D] using hg

theorem planar_prefix {V : Type} (es : List (V × V)) (p q : V)
    (H : Hypermap (2*es.length+2)) (hp : IsGraphEdge H.edge)
    (hn : ∀ x y, Orbit H.node x y ↔
      halfEdgeEnd (es ++ [(p,q)]) x.val=halfEdgeEnd (es ++ [(p,q)]) y.val)
    (hg : H.Planar) (u v : Fin (2*es.length))
    (h0 : H.node (Fin.natAdd (2*es.length) 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd (2*es.length) 1)=Fin.castAdd 2 v) : PlanarGraph es := by
  let D := graphBoundary H hp u v h0 h1
  refine ⟨eraseMap H D,erased_graph H hp u v h0 h1,?_,
    erased_planar H D (erased_graph H hp u v h0 h1) hg⟩
  intro x y
  have h := hn (Fin.castAdd 2 x) (Fin.castAdd 2 y)
  simp only [Fin.val_castAdd,halfEdgeEnd_prefix] at h
  exact (old_node_orbit_iff H D x y).trans h

theorem planar_delete_last {V : Type} (es : List (V × V)) (p q : V) (hne : p ≠ q)
    (dp dq : Fin (2*es.length)) (hep : endOf es dp=p) (heq : endOf es dq=q)
    (hplanar : PlanarGraph (es ++ [(p,q)])) : PlanarGraph es := by
  unfold PlanarGraph at hplanar
  have hsize : 2*(es ++ [(p,q)]).length=2*es.length+2 := by simp [Nat.mul_add]
  rw [hsize] at hplanar
  obtain ⟨H,hp,hn,hg⟩ := hplanar
  have hleft : halfEdgeEnd (es ++ [(p,q)]) (Fin.natAdd (2*es.length) (0 : Fin 2)).val=some p := by
    simpa using last_left es p q
  have hright : halfEdgeEnd (es ++ [(p,q)]) (Fin.natAdd (2*es.length) (1 : Fin 2)).val=some q := by
    simpa using last_right es p q
  have hop : Orbit H.node (Fin.natAdd (2*es.length) 0) (Fin.castAdd 2 dp) :=
    (hn _ _).mpr (by simp only [hleft,Fin.val_castAdd,halfEdgeEnd_prefix,halfEdgeEnd_endOf,hep])
  have hoq : Orbit H.node (Fin.natAdd (2*es.length) 1) (Fin.castAdd 2 dq) :=
    (hn _ _).mpr (by simp only [hright,Fin.val_castAdd,halfEdgeEnd_prefix,halfEdgeEnd_endOf,heq])
  have hsep : ¬Orbit H.node (Fin.natAdd (2*es.length) 0) (Fin.natAdd (2*es.length) 1) := by
    intro h
    have he := (hn _ _).mp h
    rw [hleft,hright] at he
    exact hne (Option.some.inj he)
  obtain ⟨u,h0⟩ := successor_old H 0 dp hop (by
    intro t ht
    fin_cases t
    · exact False.elim (ht rfl)
    · exact hsep)
  obtain ⟨v,h1⟩ := successor_old H 1 dq hoq (by
    intro t ht
    fin_cases t
    · exact fun h => hsep (orbit_symm (hm_node_inj H) h)
    · exact False.elim (ht rfl))
  exact planar_prefix es p q H hp hn hg u v h0 h1

#print axioms erased_planar
#print axioms planar_prefix
#print axioms planar_delete_last

end CPGPlanarDeleteIncident
