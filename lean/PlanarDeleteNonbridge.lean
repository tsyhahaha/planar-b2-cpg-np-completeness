import PlanarEdgeErasure
import EdgeListWalk

/-! Delete a non-loop edge when its endpoints are connected by an ordinary
walk in the remaining edge list. All rotation-boundary and non-leaf premises
of the erasure construction are derived from the actual input embedding.
-/

set_option autoImplicit false

namespace CPGPlanarDeleteNonbridge
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGPlanarVertexSplit CPGPlanarEdgeErasure CPGEdgeErasureRotation CPGEdgeErasureBoundary CPGEdgeListWalk

theorem last_left {V : Type} (es : List (V × V)) (p q : V) :
    halfEdgeEnd (es ++ [(p,q)]) (2*es.length)=some p := by
  rw [halfEdgeEnd,show (2*es.length)/2=es.length by omega,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem last_right {V : Type} (es : List (V × V)) (p q : V) :
    halfEdgeEnd (es ++ [(p,q)]) (2*es.length+1)=some q := by
  rw [halfEdgeEnd,show (2*es.length+1)/2=es.length by omega,List.getElem?_append_right (Nat.le_refl _)]
  simp [show (2*es.length+1)%2=1 by omega,show Nat.beq 1 0=false by decide]

theorem adjacent_endpoints {V : Type} (es : List (V × V)) {p q : V}
    (h : (p,q) ∈ es ∨ (q,p) ∈ es) :
    ∃ x y : Fin (2*es.length), endOf es x=p ∧ endOf es y=q := by
  have one {u v : V} (he : (u,v) ∈ es) :
      ∃ x y : Fin (2*es.length), endOf es x=u ∧ endOf es y=v := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp he
    refine ⟨⟨2*i,by omega⟩,⟨2*i+1,by omega⟩,?_,?_⟩
    · simp [endOf,he]
    · simp [endOf,show (2*i+1)/2=i by omega,show Nat.beq 1 0=false by decide,he]
  rcases h with h|h
  · exact one h
  · obtain ⟨x,y,hx,hy⟩ := one h
    exact ⟨y,x,hy,hx⟩

theorem walk_endpoints {V : Type} (es : List (V × V)) {p q : V} (h : Walk es p q) (hne : p ≠ q) :
    ∃ x y : Fin (2*es.length), endOf es x=p ∧ endOf es y=q := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b c hpre hbc ih =>
    obtain ⟨db,dc,hb,hc⟩ := adjacent_endpoints es hbc
    by_cases hpb : p=b
    · exact ⟨db,dc,hb.trans hpb.symm,hc⟩
    · obtain ⟨dp,_,hp,_⟩ := ih hpb
      exact ⟨dp,dc,hp,hc⟩

theorem successor_old {n : Nat} (H : Hypermap (n+2)) (s : Fin 2) (x : Fin n)
    (hx : Orbit H.node (Fin.natAdd n s) (Fin.castAdd 2 x))
    (hsep : ∀ t : Fin 2, t ≠ s → ¬Orbit H.node (Fin.natAdd n s) (Fin.natAdd n t)) :
    ∃ u : Fin n, H.node (Fin.natAdd n s)=Fin.castAdd 2 u := by
  generalize hz : H.node (Fin.natAdd n s)=z
  induction z using Fin.addCases with
  | left z => exact ⟨z,rfl⟩
  | right t =>
    by_cases ht : t=s
    · have hfix : H.node (Fin.natAdd n s)=Fin.natAdd n s := hz.trans (congrArg (Fin.natAdd n) ht)
      have hi (k : Nat) : iterate H.node k (Fin.natAdd n s)=Fin.natAdd n s := by
        induction k with
        | zero => rfl
        | succ k ih => simpa only [iterate,hfix] using ih
      obtain ⟨k,hk⟩ := hx
      rw [hi] at hk
      have hv := congrArg (fun z : Fin (n+2) => z.val) hk
      have := x.isLt
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
      omega
    · exact False.elim (hsep t ht ⟨1,hz⟩)

theorem planar_delete_last {V : Type} (es : List (V × V)) (p q : V) (hne : p ≠ q)
    (hw : Walk es p q) (hplanar : PlanarGraph (es ++ [(p,q)])) : PlanarGraph es := by
  unfold PlanarGraph at hplanar
  have hsize : 2*(es ++ [(p,q)]).length=2*es.length+2 := by simp [Nat.mul_add]
  rw [hsize] at hplanar
  obtain ⟨H,hp,hn,hg⟩ := hplanar
  obtain ⟨dp,dq,hep,heq⟩ := walk_endpoints es hw hne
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
  let D := graphBoundary H hp u v h0 h1
  let G := eraseMap H D
  have hG : IsGraphEdge G.edge := erased_graph H hp u v h0 h1
  have hends : ∀ x y, Orbit G.node x y ↔ endOf es x=endOf es y := by
    intro x y
    have hh := (old_node_orbit_iff H D x y).trans (hn _ _)
    simpa only [Fin.val_castAdd,halfEdgeEnd_prefix,halfEdgeEnd_endOf,Option.some.injEq] using hh
  have ha : endOf es D.a=p := by
    have he := (hn (Fin.castAdd 2 D.a) (Fin.natAdd (2*es.length) 0)).mp ⟨1,D.node_a⟩
    simpa only [Fin.val_castAdd,halfEdgeEnd_prefix,halfEdgeEnd_endOf,hleft,Option.some.injEq] using he
  have hb : endOf es D.b=q := by
    have he := (hn (Fin.castAdd 2 D.b) (Fin.natAdd (2*es.length) 1)).mp ⟨1,D.node_b⟩
    simpa only [Fin.val_castAdd,halfEdgeEnd_prefix,halfEdgeEnd_endOf,hright,Option.some.injEq] using he
  exact planar_prefix es p q H hp hn hg u v h0 h1
    (walk_reach es G hG hends hw D.a D.b ha hb)

#print axioms walk_endpoints
#print axioms successor_old
#print axioms planar_delete_last

end CPGPlanarDeleteNonbridge
