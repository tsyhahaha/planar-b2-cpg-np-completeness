import OrderedPlanarity
import ErasureFirstReturn
import PlanarDeleteIncident

/-! Delete the actual last edge while retaining the exact first-return
relation to a fixed source rotation. Endpoint incidence supplies the splice. -/

set_option autoImplicit false

namespace CPGOrderedEdgeDeletion
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGFirstReturn
open CPGPlanarVertexSplit CPGPlanarEdgeErasure CPGEdgeErasureRotation CPGEdgeErasureBoundary
open CPGPlanarDeleteNonbridge CPGOrderedPlanarity

theorem successors {V : Type} (es : List (V × V)) (p q : V) (hne : p ≠ q)
    (H : Hypermap (2*es.length+2))
    (hn : ∀ x y, Orbit H.node x y ↔
      halfEdgeEnd (es ++ [(p,q)]) x.val=halfEdgeEnd (es ++ [(p,q)]) y.val)
    (dp dq : Fin (2*es.length)) (hep : endOf es dp=p) (heq : endOf es dq=q) :
    ∃ u v : Fin (2*es.length),
      H.node (Fin.natAdd (2*es.length) 0)=Fin.castAdd 2 u ∧
      H.node (Fin.natAdd (2*es.length) 1)=Fin.castAdd 2 v := by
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
  exact ⟨u,v,h0,h1⟩

theorem ordered_prefix {V : Type} (es : List (V × V)) (p q : V) (source : Nat → Nat)
    (H : Hypermap (2*es.length+2)) (hp : IsGraphEdge H.edge)
    (hn : ∀ x y, Orbit H.node x y ↔
      halfEdgeEnd (es ++ [(p,q)]) x.val=halfEdgeEnd (es ++ [(p,q)]) y.val)
    (hg : H.Planar) (ho : Induces source H.node Fin.val)
    (u v : Fin (2*es.length))
    (h0 : H.node (Fin.natAdd (2*es.length) 0)=Fin.castAdd 2 u)
    (h1 : H.node (Fin.natAdd (2*es.length) 1)=Fin.castAdd 2 v) : Ordered es source := by
  let D := graphBoundary H hp u v h0 h1
  refine ⟨eraseMap H D,erased_graph H hp u v h0 h1,?_,
    CPGPlanarDeleteIncident.erased_planar H D (erased_graph H hp u v h0 h1) hg,
    CPGErasureFirstReturn.preserves_source H D source ho⟩
  intro x y
  have h := hn (Fin.castAdd 2 x) (Fin.castAdd 2 y)
  simp only [Fin.val_castAdd,halfEdgeEnd_prefix] at h
  exact (old_node_orbit_iff H D x y).trans h

theorem delete_last {V : Type} (es : List (V × V)) (p q : V) (source : Nat → Nat)
    (hne : p ≠ q) (dp dq : Fin (2*es.length)) (hep : endOf es dp=p) (heq : endOf es dq=q)
    (h : Ordered (es ++ [(p,q)]) source) : Ordered es source := by
  unfold Ordered at h
  have hsize : 2*(es ++ [(p,q)]).length=2*es.length+2 := by simp [Nat.mul_add]
  rw [hsize] at h
  obtain ⟨H,hp,hn,hg,ho⟩ := h
  obtain ⟨u,v,h0,h1⟩ := successors es p q hne H hn dp dq hep heq
  exact ordered_prefix es p q source H hp hn hg ho u v h0 h1

#print axioms successors
#print axioms ordered_prefix
#print axioms delete_last

end CPGOrderedEdgeDeletion
