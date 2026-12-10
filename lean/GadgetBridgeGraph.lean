import GadgetBridgeOrbits
import Complexity.Planar.Incidence

/-! A bridge to a fresh, exact F52 preserves graph planarity. The old attachment
vertex is required to have an incident dart; this covers core attachment targets
once their incidence is supplied. No satisfiability or CPG drawing is assumed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace CPGGadgetBridgeGraph
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGGadgetBridgePlanarity CPGGadgetBridgeOrbits CPGCoordinateCertificate

def liftVertex {V : Type} (root : V) (x : Nat) : Sum V Nat :=
  if x = 0 then .inl root else .inr (x-1)

def attachEdges {V : Type} (es : List (V × V)) (root : V) : List (Sum V Nat × Sum V Nat) :=
  es.map (fun e => (Sum.inl e.1,Sum.inl e.2)) ++
    CPGGadgetBridgeMap.edges.map (fun e => (liftVertex root e.1,liftVertex root e.2))

theorem attachEdges_exact {V : Type} (es : List (V × V)) (root : V) :
    attachEdges es root = es.map (fun e => (Sum.inl e.1,Sum.inl e.2)) ++
      [(Sum.inl root,Sum.inr 0)] ++ gadgetEdges.map (fun e => (Sum.inr e.1,Sum.inr e.2)) := by
  simp [attachEdges,CPGGadgetBridgeMap.edges,liftVertex,List.map_map,Function.comp_def,List.append_assoc]

theorem halfEdgeEnd_map {V W : Type} (es : List (V × V)) (f : V → W) (d : Nat) :
    halfEdgeEnd (es.map (fun e => (f e.1,f e.2))) d = (halfEdgeEnd es d).map f := by
  simp only [halfEdgeEnd,List.getElem?_map,Option.map_map]
  congr 1
  funext e
  cases Nat.beq (d%2) 0 <;> rfl

theorem end_old {V : Type} (es : List (V × V)) (root : V) (d : Fin (2*es.length)) :
    halfEdgeEnd (attachEdges es root) (Fin.castAdd 274 d).val =
      (halfEdgeEnd es d.val).map Sum.inl := by
  rw [attachEdges,halfEdgeEnd_append_left _ _ _ (by simpa using d.isLt),halfEdgeEnd_map]
  rfl

theorem end_fresh {V : Type} (es : List (V × V)) (root : V) (d : Fin 274) :
    halfEdgeEnd (attachEdges es root) (Fin.natAdd (2*es.length) d).val =
      some (liftVertex root (CPGGadgetBridgeMap.EN d.val)) := by
  rw [attachEdges,halfEdgeEnd_append_right _ _ _ (by simp),halfEdgeEnd_map]
  simp only [List.length_map,Fin.val_natAdd,Nat.add_sub_cancel_left]
  rw [CPGGadgetBridgeMap.graph_ends]
  rfl

theorem option_inl_injective {V : Type} : Function.Injective (fun x : Option V => x.map (Sum.inl : V → Sum V Nat)) := by
  intro x y h
  cases x <;> cases y <;> simp_all

theorem planar_of_incident {V : Type} (es : List (V × V)) (root : V)
    (a : Fin (2*es.length)) (ha : halfEdgeEnd es a.val = some root) (hplanar : PlanarGraph es) :
    PlanarGraph (attachEdges es root) := by
  obtain ⟨G,hp,hnode,hG⟩ := hplanar
  have he := graphEdge_involutive hp
  have hlen : 2*(attachEdges es root).length = 2*es.length+274 := by
    have hq : CPGGadgetBridgeMap.edges.length = 137 := by decide
    simp only [attachEdges,List.length_append,List.length_map,hq]
    omega
  unfold PlanarGraph
  rw [hlen]
  refine ⟨extension G a he,edge_pairing G a he hp,?_,planar G a he hp hG⟩
  have old_same (x y : Fin (2*es.length)) :
      cmin G.node x = cmin G.node y ↔ halfEdgeEnd es x.val = halfEdgeEnd es y.val :=
    (orbit_iff_cmin (hm_node_inj G) x y).symm.trans (hnode x y)
  intro x y
  change Orbit (extension G a he).node x y ↔ _
  rw [node_orbit_iff]
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      simp only [nodeLabel,Fin.addCases_left,Sum.inl.injEq,end_old]
      rw [old_same]
      exact ⟨fun h => congrArg (fun z : Option V => z.map (Sum.inl : V → Sum V Nat)) h,
        fun h => option_inl_injective (V := V) h⟩
    | right y =>
      by_cases hy : y = 0
      · subst y
        have hz : CPGGadgetBridgeMap.EN 0 = 0 := by decide
        rw [end_old,end_fresh]
        simp only [nodeLabel,Fin.addCases_left,Fin.addCases_right,Fin.val_zero,hz,liftVertex,
          ↓reduceIte,Sum.inl.injEq]
        rw [old_same,ha]
        exact ⟨fun h => by rw [h]; rfl,fun h => option_inl_injective (by simpa using h)⟩
      · have hn : CPGGadgetBridgeMap.EN y.val ≠ 0 := by
          intro h; exact hy ((CPGGadgetBridgeMap.node_zero y).mp h)
        simp only [nodeLabel,Fin.addCases_left,Fin.addCases_right,if_neg hy,Sum.inl_ne_inr,
          end_old,end_fresh,liftVertex,if_neg hn]
        cases halfEdgeEnd es x.val <;> simp
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      by_cases hx : x = 0
      · subst x
        have hz : CPGGadgetBridgeMap.EN 0 = 0 := by decide
        rw [end_old,end_fresh]
        simp only [nodeLabel,Fin.addCases_left,Fin.addCases_right,Fin.val_zero,hz,liftVertex,
          ↓reduceIte,Sum.inl.injEq]
        rw [old_same,ha]
        exact ⟨fun h => by rw [←h]; rfl,fun h => option_inl_injective (by simpa using h)⟩
      · have hn : CPGGadgetBridgeMap.EN x.val ≠ 0 := by
          intro h; exact hx ((CPGGadgetBridgeMap.node_zero x).mp h)
        simp only [nodeLabel,Fin.addCases_left,Fin.addCases_right,if_neg hx,Sum.inr_ne_inl,
          end_old,end_fresh,liftVertex,if_neg hn]
        cases halfEdgeEnd es y.val <;> simp
    | right y =>
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst x; subst y; simp
      · have hn : CPGGadgetBridgeMap.EN y.val ≠ 0 := by
          intro h; exact hy ((CPGGadgetBridgeMap.node_zero y).mp h)
        subst x
        have hz : CPGGadgetBridgeMap.EN 0 = 0 := by decide
        rw [end_fresh,end_fresh]
        simp [nodeLabel,hy,hz,liftVertex,hn]
      · have hn : CPGGadgetBridgeMap.EN x.val ≠ 0 := by
          intro h; exact hx ((CPGGadgetBridgeMap.node_zero x).mp h)
        subst y
        have hz : CPGGadgetBridgeMap.EN 0 = 0 := by decide
        rw [end_fresh,end_fresh]
        simp [nodeLabel,hx,hz,liftVertex,hn]
      · have hn : CPGGadgetBridgeMap.EN x.val ≠ 0 := by
          intro h; exact hx ((CPGGadgetBridgeMap.node_zero x).mp h)
        have hn' : CPGGadgetBridgeMap.EN y.val ≠ 0 := by
          intro h; exact hy ((CPGGadgetBridgeMap.node_zero y).mp h)
        simp only [nodeLabel,Fin.addCases_right,if_neg hx,if_neg hy,Sum.inr.injEq,
          end_fresh,liftVertex,if_neg hn,if_neg hn',Option.some.injEq]
        omega

#print axioms attachEdges_exact
#print axioms halfEdgeEnd_map
#print axioms planar_of_incident

end CPGGadgetBridgeGraph
