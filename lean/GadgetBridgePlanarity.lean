import PlanarBridgeRotation
import GadgetBridgeMap

/-! Euler bounds for adjoining the exact F52 through a bridge. This proves
planarity of the spliced hypermap for an arbitrary old planar hypermap. The
separate graph-interface obligation is to identify its node orbits and edge
ends with the serialized augmented graph. -/

set_option autoImplicit false

namespace CPGGadgetBridgePlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarBridgeRotation
namespace Q
abbrev map := CPGGadgetBridgeMap.map
end Q

variable {n : Nat} (G : Hypermap n) (a : Fin n) (he : Function.Involutive G.edge)

abbrev extension := splice G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
local notation "H" => extension G a he
local notation "old" => Fin.castAdd 274
local notation "fresh" => Fin.natAdd n

noncomputable def nodeLabel : Fin (n+274) → Sum (Fin n) Nat :=
  Fin.addCases (fun x => .inl (cmin G.node x))
    (fun y => if y = 0 then .inl (cmin G.node a) else .inr (CPGGadgetBridgeMap.EN y.val))

theorem nodeLabel_invariant (x : Fin (n+274)) : nodeLabel G a ((H).node x) = nodeLabel G a x := by
  induction x using Fin.addCases with
  | left x =>
    by_cases hx : G.node x = a
    · have hc : cmin G.node a = cmin G.node x := by rw [←hx]; exact cmin_step (hm_node_inj G) x
      simp [extension,node_old,nodeLabel,hx,hc]
    · simp [extension,node_old,nodeLabel,hx,cmin_step (hm_node_inj G)]
  | right y =>
    by_cases hy : y = 0
    · subst y
      simp [extension,node_fresh,nodeLabel]
    · have hn : Q.map.node y ≠ 0 := by
        intro hz
        apply hy
        apply hm_node_inj Q.map
        simpa only [CPGGadgetBridgeMap.leaf] using hz
      simp [extension,node_fresh,nodeLabel,hy,hn,CPGGadgetBridgeMap.node_label]

theorem node_count : cycleCount G.node + 52 ≤ cycleCount (H).node := by
  let extra := (List.finRange 52).map (fun v => fresh (CPGGadgetBridgeMap.nodeRep v))
  have labels : extra.map (nodeLabel G a) = (List.finRange 52).map (fun v => Sum.inr (v.val+1)) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro v _
    have hn : CPGGadgetBridgeMap.nodeRep v ≠ 0 := by
      intro hz
      have h := CPGGadgetBridgeMap.node_rep_label v
      rw [hz] at h
      have hz0 : CPGGadgetBridgeMap.EN 0 = 0 := by decide
      change CPGGadgetBridgeMap.EN 0 = v.val+1 at h
      rw [hz0] at h
      omega
    simp [nodeLabel,hn,CPGGadgetBridgeMap.node_rep_label]
  have hd : (extra.map (nodeLabel G a)).Nodup := by
    rw [labels]
    apply (List.nodup_finRange 52).map
    intro v w h
    have hv := Sum.inr.inj h
    exact Fin.ext (by omega)
  have hn : ∀ x ∈ extra, ∃ y, nodeLabel G a x = Sum.inr y := by
    intro x hx
    have hmem : nodeLabel G a x ∈ extra.map (nodeLabel G a) := List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [labels] at hmem
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hmem
    exact ⟨v.val+1,hv.symm⟩
  have bound := cycleCount_extend_ge G.node (hm_node_inj G) (H).node old (nodeLabel G a)
    (nodeLabel_invariant G a he) (fun x => by simp [nodeLabel]) extra hd hn
  simpa [extra] using bound

noncomputable def faceLabel : Fin (n+274) → Sum (Fin n) Nat :=
  Fin.addCases (fun x => .inl (cmin G.face x))
    (fun y => if CPGGadgetBridgeMap.FL y.val = 0 then .inl (cmin G.face (G.edge a))
      else .inr (CPGGadgetBridgeMap.FL y.val))

theorem faceLabel_invariant (x : Fin (n+274)) : faceLabel G a ((H).face x) = faceLabel G a x := by
  induction x using Fin.addCases with
  | left x =>
    by_cases hx : G.edge x = a
    · have hx' : G.edge a = x := by rw [←hx,he]
      simp [extension,face_old,faceLabel,hx,hx',CPGGadgetBridgeMap.face_zero]
    · simp [extension,face_old,faceLabel,hx,cmin_step (hm_face_inj G)]
  | right y =>
    by_cases hy : Q.map.edge y = 0
    · have hf : Q.map.face y = 0 := by
        apply hm_node_inj Q.map
        rw [CPGGadgetBridgeMap.leaf]
        have heq : Q.map.edge 0 = y := by rw [←hy,CPGGadgetBridgeMap.edge_involutive]
        rw [←heq,Q.map.edgeK]
      have hl : CPGGadgetBridgeMap.FL y.val = 0 := by
        rw [←CPGGadgetBridgeMap.face_label y,hf]
        exact CPGGadgetBridgeMap.face_zero
      simp [extension,face_fresh,faceLabel,hy,hl,cmin_step (hm_face_inj G)]
    · simp [extension,face_fresh,faceLabel,hy,CPGGadgetBridgeMap.face_label]

theorem face_count : cycleCount G.face + 85 ≤ cycleCount (H).face := by
  let extra := (List.finRange 85).map (fun v => fresh (CPGGadgetBridgeMap.faceRep v))
  have labels : extra.map (faceLabel G a) =
      (List.finRange 85).map (fun v => Sum.inr (CPGGadgetBridgeMap.faceRep v).val) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro v _
    have hn := (CPGGadgetBridgeMap.face_rep_label v).2
    rw [(CPGGadgetBridgeMap.face_rep_label v).1] at hn
    simp [faceLabel,(CPGGadgetBridgeMap.face_rep_label v).1,hn]
  have hd : (extra.map (faceLabel G a)).Nodup := by
    rw [labels]
    apply (List.nodup_finRange 85).map
    intro v w h
    exact CPGGadgetBridgeMap.face_rep_injective (Fin.ext (Sum.inr.inj h))
  have hn : ∀ x ∈ extra, ∃ y, faceLabel G a x = Sum.inr y := by
    intro x hx
    have hmem : faceLabel G a x ∈ extra.map (faceLabel G a) := List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [labels] at hmem
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hmem
    exact ⟨_,hv.symm⟩
  have bound := cycleCount_extend_ge G.face (hm_face_inj G) (H).face old (faceLabel G a)
    (faceLabel_invariant G a he) (fun x => by simp [faceLabel]) extra hd hn
  simpa [extra] using bound

theorem component_count : (H).componentCount ≤ G.componentCount :=
  components_le G Q.map a 0 he CPGGadgetBridgeMap.edge_involutive CPGGadgetBridgeMap.leaf
    CPGGadgetBridgeMap.connected

theorem edge_pairing {e : Nat} (G : Hypermap (2*e)) (a : Fin (2*e))
    (he : Function.Involutive G.edge) (hp : IsGraphEdge G.edge) :
    IsGraphEdge (extension G a he).edge := by
  intro x
  induction x using Fin.addCases with
  | left x => simpa [extension] using hp x
  | right y =>
    have hq := CPGGadgetBridgeMap.edge_pairing y
    simp only [extension,edge_fresh,Fin.val_natAdd]
    have hmod : (2*e+y.val)%2 = y.val%2 := by omega
    rw [hmod,hq]
    rcases Nat.mod_two_eq_zero_or_one y.val with h0|h1
    · simp [h0,Nat.add_assoc]
    · simp only [h1,show Nat.beq 1 0 = false by decide,Bool.cond_false]
      omega

theorem planar {e : Nat} (G : Hypermap (2*e)) (a : Fin (2*e))
    (he : Function.Involutive G.edge) (hp : IsGraphEdge G.edge) (hplanar : G.Planar) :
    (extension G a he).Planar := by
  have hedges := graphEdge_cycleCount (show 2*e+274 = 2*(e+137) by omega) (edge_pairing G a he hp)
  have hold := graphEdge_cycleCount rfl hp
  have hbound := (planar_iff G).mp hplanar
  unfold Hypermap.eulerRhs at hbound
  rw [hold] at hbound
  apply planar_of_bounds (extension G a he) (e+137) (cycleCount G.node+52)
    (cycleCount G.face+85) G.componentCount
    (by omega) (node_count G a he) (face_count G a he) (component_count G a he)
  omega

#print axioms nodeLabel_invariant
#print axioms node_count
#print axioms faceLabel_invariant
#print axioms face_count
#print axioms component_count
#print axioms edge_pairing
#print axioms planar

end CPGGadgetBridgePlanarity
