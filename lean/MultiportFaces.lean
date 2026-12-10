import MultiportSplice

/-! Boundary-face compatibility for a multiport patch. The next port reached
around its outer face is the predecessor in the source node's rotation.
Inner faces have separate finite labels and explicit representatives. -/

set_option autoImplicit false

namespace CPGMultiportFaces
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGMultiportBoundary CPGMultiportSplice

structure FaceRoute {m r : Nat} (Q : Hypermap m) (B : LeafPorts Q r)
    (P : Equiv.Perm (Fin r)) (f : Nat) where
  label : Fin m → Fin r ⊕ Fin f
  port : ∀ i, label (B.dart i)=Sum.inl (P.symm i)
  edge_port : ∀ i, label (Q.edge (B.dart i))=Sum.inl i
  step : ∀ y, B.index (Q.edge y)=none → label (Q.face y)=label y
  representative : Fin f → Fin m
  rep_label : ∀ j, label (representative j)=Sum.inr j

variable {n m r f : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
  (R : FaceRoute Q B A.order f)
local notation "H" => splice G Q A B he hq
local notation "old" => Fin.castAdd m
local notation "fresh" => Fin.natAdd n

noncomputable def faceLabel : Fin (n+m) → Fin n ⊕ Fin f :=
  Fin.addCases (fun x => .inl (cmin G.face x))
    (fun y => match R.label y with
      | .inl i => .inl (cmin G.face (A.dart i))
      | .inr j => .inr j)

include he in
theorem face_predecessor {x : Fin n} {i : Fin r} (hi : A.index (G.edge x)=some i) :
    G.face x=A.dart (A.order.symm i) := by
  apply hm_node_inj G
  rw [A.node_dart,Equiv.apply_symm_apply,A.toPorts.dart_of_index hi]
  simpa only [he x] using G.edgeK (G.edge x)

theorem label_step (x : Fin (n+m)) : faceLabel G Q A B R ((H).face x)=faceLabel G Q A B R x := by
  induction x using Fin.addCases with
  | left x =>
    cases hx : A.index (G.edge x) with
    | none => simp [faceLabel,hx,cmin_step (hm_face_inj G)]
    | some i =>
      have hf := face_predecessor G A he hx
      simp [faceLabel,hx,R.port,←hf,cmin_step (hm_face_inj G)]
  | right y =>
    cases hy : B.index (Q.edge y) with
    | none => simp [faceLabel,hy,R.step y hy]
    | some i =>
      have hi := B.toPorts.dart_of_index hy
      have ht : y=Q.edge (B.dart i) := by rw [hi,hq y]
      have hl : R.label y=Sum.inl i := by rw [ht,R.edge_port]
      simp [faceLabel,hy,hl]

include R in
theorem faces_ge : cycleCount G.face+f ≤ cycleCount (H).face := by
  let extra := (List.finRange f).map (fun j => fresh (R.representative j))
  have hl : extra.map (faceLabel G Q A B R)=(List.finRange f).map Sum.inr := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro j _
    simp [faceLabel,R.rep_label]
  have hd : (extra.map (faceLabel G Q A B R)).Nodup := by
    rw [hl]
    exact (List.nodup_finRange f).map Sum.inr_injective
  have hn : ∀ x ∈ extra, ∃ j, faceLabel G Q A B R x=Sum.inr j := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨j,by simp [faceLabel,R.rep_label]⟩
  have hb := cycleCount_extend_ge G.face (hm_face_inj G) (H).face old
    (faceLabel G Q A B R) (label_step G Q A B he hq R)
    (by intro x; simp [faceLabel]) extra hd hn
  simpa only [extra,List.length_map,List.length_finRange] using hb

#print axioms face_predecessor
#print axioms label_step
#print axioms faces_ge

end CPGMultiportFaces
