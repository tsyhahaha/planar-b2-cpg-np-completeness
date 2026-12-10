import MapCountReflection
import CofacialEdgeOrbits

/-! Reverse count bounds for the explicit edge insertion. No same-face
condition is assumed: the operation may split or merge face cycles. Removing
its edge loses at most one face cycle and preserves the vertex cycles.
-/

set_option autoImplicit false

namespace CPGEdgeRemovalCycleCounts
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGMapCountReflection
open CPGCofacialEdgeRotation

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

theorem node_count_le : cycleCount (H).node ≤ cycleCount G.node := by
  apply cycles_le_of_reflect (H).node G.node (hm_node_inj H) (hm_node_inj G)
    (CPGCofacialEdgePlanarity.anchor G a b)
  intro x y h
  apply (CPGCofacialEdgeOrbits.node_orbit_iff G a b hne x y).mpr
  simp only [CPGCofacialEdgePlanarity.nodeLabel,Sum.inl.injEq]
  exact (orbit_iff_cmin (hm_node_inj G) _ _).mp h

noncomputable def mergedLabel (x : Fin (n+2)) : Fin (n+2) :=
  if cmin (H).face x=cmin (H).face (fresh 1) then cmin (H).face (fresh 0)
  else cmin (H).face x

theorem mergedLabel_step (x : Fin (n+2)) : mergedLabel G a b hne ((H).face x)=mergedLabel G a b hne x := by
  simp only [mergedLabel,cmin_step (hm_face_inj H)]

theorem mergedLabel_fresh : mergedLabel G a b hne (fresh 0)=mergedLabel G a b hne (fresh 1) := by
  simp [mergedLabel]

theorem old_label_invariant (x : Fin n) :
    mergedLabel G a b hne (old (G.face x))=mergedLabel G a b hne (old x) := by
  have ha : mergedLabel G a b hne (old a)=mergedLabel G a b hne (fresh 1) := by
    simpa only [face_fresh,show (1 : Fin 2) ≠ 0 by decide,ite_false] using mergedLabel_step G a b hne (fresh 1)
  have hb : mergedLabel G a b hne (old b)=mergedLabel G a b hne (fresh 0) := by
    simpa only [face_fresh,ite_true] using mergedLabel_step G a b hne (fresh 0)
  have hs := mergedLabel_step G a b hne (old x)
  by_cases hxa : G.face x=a
  · simp only [face_old,hxa,ite_true] at hs
    rw [hxa]
    exact ha.trans ((mergedLabel_fresh G a b hne).symm.trans hs)
  · by_cases hxb : G.face x=b
    · simp only [face_old,hxb,Ne.symm hne,ite_false,ite_true] at hs
      rw [hxb]
      exact hb.trans ((mergedLabel_fresh G a b hne).trans hs)
    · simpa only [face_old,hxa,hxb,ite_false] using hs

def faceProjection : Fin (n+2) → Fin n := Fin.addCases id (fun y => if y=0 then b else a)

theorem faceProjection_cmin (x : Fin (n+2)) :
    cmin (H).face (old (faceProjection a b x))=cmin (H).face x := by
  induction x using Fin.addCases with
  | left x => simp only [faceProjection,Fin.addCases_left,id_eq]
  | right y =>
    simpa only [faceProjection,Fin.addCases_right,face_fresh] using
      cmin_step (hm_face_inj H) (fresh y)

theorem face_count_le : cycleCount (H).face ≤ cycleCount G.face+1 := by
  apply cycles_le_add_one (H).face (hm_face_inj H) G.face (faceProjection a b)
    (fun x => mergedLabel G a b hne (old x)) (cmin (H).face (fresh 1))
    (old_label_invariant G a b hne)
  intro x hx
  simp only [mergedLabel,faceProjection_cmin,hx,ite_false]

#print axioms node_count_le
#print axioms old_label_invariant
#print axioms face_count_le

end CPGEdgeRemovalCycleCounts
