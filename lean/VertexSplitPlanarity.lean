import PermutationCut
import VertexSplitRotation

/-! Euler bounds for the explicit vertex split. Its two cuts must be distinct
darts of one node orbit. The separating arc is derived from that orbit. -/

set_option autoImplicit false

namespace CPGVertexSplitPlanarity
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGPermutationCut CPGVertexSplitRotation

variable {n : Nat} (G : Hypermap n) (a b : Fin n)
    (he : Function.Involutive G.edge) (hne : a ≠ b) (C : Cut G.node a b)

local notation "H" => splitMap G a b he hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

noncomputable def nodeLabel : Fin (n+2) → Sum (Fin n) Unit := by
  classical
  exact Fin.addCases (fun x => if C.Member x then .inr () else .inl (cmin G.node x))
    (fun y => if y=0 then .inl (cmin G.node b) else .inr ())

theorem nodeLabel_invariant (x : Fin (n+2)) : nodeLabel G a b C ((H).node x) = nodeLabel G a b C x := by
  classical
  induction x using Fin.addCases with
  | left x =>
    by_cases ha : G.node x = a
    · have hn := C.not_member_before_a ha
      have hc : cmin G.node b = cmin G.node x := by
        rw [C.endpoint_cmin (hm_node_inj G),←ha,cmin_step (hm_node_inj G)]
      simp [nodeLabel,ha,hn,hc]
    · by_cases hb : G.node x = b
      · have hm := C.member_before_b (hm_node_inj G) hb
        simp [nodeLabel,hb,Ne.symm hne,hm]
      · simp [nodeLabel,ha,hb,C.member_next (hm_node_inj G) ha hb,cmin_step (hm_node_inj G)]
  | right y =>
    fin_cases y <;> simp [nodeLabel,C.member_a,C.not_member_b]

noncomputable def representative (x : Fin n) : Fin (n+2) := by
  classical
  exact if C.Member x then old b else old x

theorem representative_label (x : Fin n) :
    nodeLabel G a b C (representative G a b C x) = Sum.inl (cmin G.node x) := by
  classical
  by_cases hx : C.Member x
  · have hc : cmin G.node b = cmin G.node x :=
      (C.endpoint_cmin (hm_node_inj G)).trans (C.member_cmin (hm_node_inj G) hx).symm
    simp [representative,nodeLabel,hx,C.not_member_b,hc]
  · simp [representative,nodeLabel,hx]

include C in
theorem node_count : cycleCount G.node + 1 ≤ cycleCount (H).node := by
  have h := cycleCount_extend_ge G.node (hm_node_inj G) (H).node
    (representative G a b C) (nodeLabel G a b C) (nodeLabel_invariant G a b he hne C)
    (representative_label G a b C) [old a]
    (by simp) (by intro x hx; simp only [List.mem_singleton] at hx; subst x
                  exact ⟨(),by simp [nodeLabel,C.member_a]⟩)
  simpa only [List.length_singleton] using h

noncomputable def faceLabel : Fin (n+2) → Sum (Fin n) Unit :=
  Fin.addCases (fun x => .inl (cmin G.face x))
    (fun y => .inl (cmin G.face (G.edge (if y=0 then b else a))))

theorem faceLabel_invariant (x : Fin (n+2)) : faceLabel G a b ((H).face x) = faceLabel G a b x := by
  induction x using Fin.addCases with
  | left x =>
    by_cases ha : G.edge x = a
    · have hx : G.edge a = x := by rw [←ha,he]
      simp [faceLabel,ha,hx]
    · by_cases hb : G.edge x = b
      · have hx : G.edge b = x := by rw [←hb,he]
        simp [faceLabel,hb,Ne.symm hne,hx]
      · simp [faceLabel,ha,hb,cmin_step (hm_face_inj G)]
  | right y =>
    simp only [face_fresh,faceLabel,Fin.addCases_left,Fin.addCases_right]
    rw [cmin_step (hm_face_inj G)]

theorem face_count : cycleCount G.face ≤ cycleCount (H).face := by
  have h := cycleCount_extend_ge G.face (hm_face_inj G) (H).face old (faceLabel G a b)
    (faceLabel_invariant G a b he hne) (fun x => by simp [faceLabel]) [] (by simp) (by simp)
  simpa only [List.length_nil,Nat.add_zero] using h

theorem edge_pairing {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (he : Function.Involutive G.edge) (hne : a ≠ b) (hp : IsGraphEdge G.edge) :
    IsGraphEdge (splitMap G a b he hne).edge := by
  intro x
  induction x using Fin.addCases with
  | left x => simpa using hp x
  | right y =>
    have hm : (2*e+y.val)%2 = y.val%2 := by omega
    simp only [edge_fresh,Fin.val_natAdd]
    rw [hm]
    fin_cases y <;> simp [show Nat.beq 1 0 = false by decide]

theorem planar_of_cut {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (he : Function.Involutive G.edge) (hne : a ≠ b) (C : Cut G.node a b)
    (hp : IsGraphEdge G.edge) (hplanar : G.Planar) :
    (splitMap G a b he hne).Planar := by
  have hedges := graphEdge_cycleCount (show 2*e+2 = 2*(e+1) by omega) (edge_pairing G a b he hne hp)
  have hold := graphEdge_cycleCount rfl hp
  have hb := (planar_iff G).mp hplanar
  unfold Hypermap.eulerRhs at hb
  rw [hold] at hb
  apply planar_of_bounds (splitMap G a b he hne) (e+1) (cycleCount G.node+1)
    (cycleCount G.face) G.componentCount
    (by omega) (node_count G a b he hne C) (face_count G a b he hne)
    (components_le G a b he hne)
  omega

theorem planar_of_same_node {e : Nat} (G : Hypermap (2*e)) (a b : Fin (2*e))
    (he : Function.Involutive G.edge) (hne : a ≠ b) (hnode : Orbit G.node a b)
    (hp : IsGraphEdge G.edge) (hplanar : G.Planar) :
    (splitMap G a b he hne).Planar :=
  planar_of_cut G a b he hne (ofOrbit hne hnode) hp hplanar

#print axioms nodeLabel_invariant
#print axioms node_count
#print axioms faceLabel_invariant
#print axioms face_count
#print axioms edge_pairing
#print axioms planar_of_same_node

end CPGVertexSplitPlanarity
