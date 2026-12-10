import NormalizedIncidencePlanarity
import NormalizedIncidenceOrbits
import SATNormalization

/-! The expanded map realizes the exact incidence multigraph of the existing
normalization. The positive implication edge is listed with its two endpoints
reversed; no vertex or undirected edge is added, omitted or identified. -/

set_option autoImplicit false

namespace CPGNormalizedIncidenceGraph
open Complexity Complexity.Planar CPGPlanarNodeOrbits
open CPGNormalizedIncidenceRotation CPGNormalizedIncidenceNodeCounts CPGNormalizedIncidenceOrbits

variable {n nc : Nat} (P C : Equiv.Perm (Fin n)) (clause : Fin n → Fin nc)

def ends (d : Fin (n*6)) : Fin n ⊕ (Fin nc ⊕ Fin n) :=
  let r := finProdFinEquiv.symm d
  ![Sum.inl r.1,Sum.inr (Sum.inl (clause r.1)),Sum.inl r.1,
    Sum.inr (Sum.inr r.1),Sum.inr (Sum.inr r.1),Sum.inl (P r.1)] r.2

def edges : List ((Fin n ⊕ (Fin nc ⊕ Fin n)) × (Fin n ⊕ (Fin nc ⊕ Fin n))) :=
  (List.finRange (n*3)).map fun r =>
    (ends P clause ⟨2*r.val,by have := r.isLt; omega⟩,
     ends P clause ⟨2*r.val+1,by have := r.isLt; omega⟩)

theorem edges_length : (edges P clause).length=n*3 := by simp [edges]

theorem edges_end (d : Fin (n*6)) : halfEdgeEnd (edges P clause) d.val=some (ends P clause d) := by
  have hi : d.val/2 < n*3 := by have := d.isLt; omega
  have hb : d.val/2 < (edges P clause).length := by rw [edges_length]; exact hi
  rw [halfEdgeEnd,List.getElem?_eq_getElem hb]
  simp only [edges,List.getElem_map,List.getElem_finRange,Option.map_some]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one d.val with h0|h1
  · simp only [h0,show Nat.beq 0 0=true from rfl,cond_true]
    congr 1
    apply Fin.ext
    change 2*(d.val/2)=d.val
    omega
  · simp only [h1,show Nat.beq 1 0=false from rfl,cond_false]
    congr 1
    apply Fin.ext
    change 2*(d.val/2)+1=d.val
    omega

theorem node_orbit_ends
    (hc : ∀ o p, Orbit C o p ↔ clause o=clause p) (x y : Fin (n*6)) :
    Orbit (expandedMap P C).node x y ↔ ends P clause x=ends P clause y := by
  rw [node_orbit_iff_label]
  have hcl (o p : Fin n) : cmin C o=cmin C p ↔ clause o=clause p :=
    (orbit_iff_cmin C.injective o p).symm.trans (hc o p)
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨p,t⟩,rfl⟩ := finProdFinEquiv.surjective y
  fin_cases s <;> fin_cases t <;> simp [nodeLabel,ends,hcl]

theorem planar (hc : ∀ o p, Orbit C o p ↔ clause o=clause p)
    (hg : (sourceMap P C).Planar) : PlanarGraph (edges P clause) := by
  unfold PlanarGraph
  rw [edges_length,show 2*(n*3)=n*6 by omega]
  refine ⟨expandedMap P C,expanded_edge_pairing P C,?_,CPGNormalizedIncidencePlanarity.planar P C hg⟩
  intro x y
  rw [edges_end,edges_end,Option.some.injEq]
  exact node_orbit_ends P C clause hc x y

def edgeOf (r : Fin n × Fin 3) :
    (Fin n ⊕ (Fin nc ⊕ Fin n)) × (Fin n ⊕ (Fin nc ⊕ Fin n)) :=
  ![(Sum.inl r.1,Sum.inr (Sum.inl (clause r.1))),
    (Sum.inl r.1,Sum.inr (Sum.inr r.1)),
    (Sum.inr (Sum.inr r.1),Sum.inl (P r.1))] r.2

theorem entry (o : Fin n) (k : Fin 3) :
    (ends P clause ⟨2*(dart o k).val,by have := (dart o k).isLt; omega⟩,
     ends P clause ⟨2*(dart o k).val+1,by have := (dart o k).isLt; omega⟩)=edgeOf P clause (o,k) := by
  have h0 : (⟨2*(dart o k).val,by have := (dart o k).isLt; omega⟩:Fin (n*6))=
      dart o ⟨2*k.val,by have := k.isLt; omega⟩ := by apply Fin.ext; simp only [dart_val]; omega
  have h1 : (⟨2*(dart o k).val+1,by have := (dart o k).isLt; omega⟩:Fin (n*6))=
      dart o ⟨2*k.val+1,by have := k.isLt; omega⟩ := by apply Fin.ext; simp only [dart_val]; omega
  rw [h0,h1]
  fin_cases k <;> simp [ends,edgeOf,dart]

theorem edges_shape : edges P clause=(List.finRange (n*3)).map
    (fun r => edgeOf P clause (finProdFinEquiv.symm r)) := by
  unfold edges
  apply List.map_inj_left.mpr
  intro r _
  obtain ⟨⟨o,k⟩,rfl⟩ := finProdFinEquiv.surjective r
  simpa only [Equiv.symm_apply_apply,dart] using entry P clause o k

theorem normalized_entry {nv : Nat} (S : CPGSATNormalization.Input nv nc n)
    (r : Fin n × Fin 3) :
    edgeOf P S.source.clause r =
      if r.2=2 then (Sum.inr (S.rawClause r),Sum.inl (CPGSATNormalization.Input.rawVar P r))
      else (Sum.inl (CPGSATNormalization.Input.rawVar P r),Sum.inr (S.rawClause r)) := by
  rcases r with ⟨o,k⟩
  fin_cases k <;> simp [edgeOf,CPGSATNormalization.Input.rawClause,CPGSATNormalization.Input.rawVar]

theorem exact_normalized_edges {nv : Nat} (S : CPGSATNormalization.Input nv nc n) :
    (edges P S.source.clause).map
      (fun e => (Sum.map id finSumFinEquiv e.1,Sum.map id finSumFinEquiv e.2)) =
      (List.finRange (n*3)).map (fun r =>
        let I := S.normalized P
        if (finProdFinEquiv.symm r).2=2 then (Sum.inr (I.clause r),Sum.inl (I.var r))
        else (Sum.inl (I.var r),Sum.inr (I.clause r))) := by
  rw [edges_shape,List.map_map]
  apply List.map_inj_left.mpr
  intro r _
  simp only [Function.comp_apply,normalized_entry]
  split_ifs <;> simp [CPGSATNormalization.Input.normalized]

#print axioms node_orbit_ends
#print axioms planar
#print axioms exact_normalized_edges

end CPGNormalizedIncidenceGraph
