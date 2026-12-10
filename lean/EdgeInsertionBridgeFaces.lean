import EdgeRemovalCycleCounts

/-! Inserting an edge between different old face cycles merges those cycles.
The count bound is proved by an explicit orbit simulation and invariant labels. -/

set_option autoImplicit false

namespace CPGEdgeInsertionBridgeFaces
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGCofacialEdgeRotation CPGEdgeRemovalCycleCounts

variable {n : Nat} (G : Hypermap n) (a b : Fin n) (hne : a ≠ b)
local notation "H" => insertMap G a b hne
local notation "old" => Fin.castAdd 2
local notation "fresh" => Fin.natAdd n

theorem to_second_cut (hsep : ¬Orbit G.face a b) (k : Nat) (x : Fin n)
    (hx : Orbit G.face b x) (hk : iterate G.face (k+1) x=b) :
    Orbit (H).face (old x) (fresh 1) := by
  have ha : G.face x ≠ a := by
    intro he
    exact hsep (orbit_symm (hm_face_inj G) (orbit_trans G.face hx ⟨1,he⟩))
  by_cases hb : G.face x=b
  · exact ⟨1,by simp [iterate,hb,Ne.symm hne]⟩
  · cases k with
    | zero => exact False.elim (hb hk)
    | succ k =>
      have hnext := to_second_cut hsep k (G.face x)
        (orbit_trans G.face hx ⟨1,rfl⟩) hk
      exact orbit_trans (H).face ⟨1,by simp [iterate,ha,hb]⟩ hnext

theorem corners_merged (hsep : ¬Orbit G.face a b) : Orbit (H).face (old a) (old b) := by
  obtain ⟨t,ht,_,hperiod⟩ := period (hm_face_inj G) b
  have hcut := to_second_cut G a b hne hsep (t-1) b (orbit_refl _ _)
    (by simpa only [Nat.sub_add_cancel ht] using hperiod)
  have hb : Orbit (H).face (old b) (old a) :=
    orbit_trans (H).face hcut ⟨1,by simp [iterate]⟩
  exact orbit_symm (hm_face_inj H) hb

theorem old_face_step (hm : Orbit (H).face (old a) (old b)) (x : Fin n) :
    Orbit (H).face (old x) (old (G.face x)) := by
  by_cases ha : G.face x=a
  · rw [ha]
    exact orbit_trans (H).face ⟨2,by simp [iterate,ha]⟩ (orbit_symm (hm_face_inj H) hm)
  · by_cases hb : G.face x=b
    · rw [hb]
      exact orbit_trans (H).face ⟨2,by simp [iterate,hb,Ne.symm hne]⟩ hm
    · exact ⟨1,by simp [iterate,ha,hb]⟩

noncomputable def label (x : Fin n) : Sum (Fin (n+2)) Unit :=
  if cmin G.face x=cmin G.face a then .inr () else .inl (cmin (H).face (old x))

noncomputable def representative (x : Fin (n+2)) : Fin n :=
  let y := faceProjection a b x
  if cmin G.face y=cmin G.face a then b else y

theorem face_count_drop (hsep : ¬Orbit G.face a b) : cycleCount (H).face+1 ≤ cycleCount G.face := by
  classical
  have hm := corners_merged G a b hne hsep
  have hold {x y : Fin n} (h : Orbit G.face x y) : Orbit (H).face (old x) (old y) :=
    orbit_simulation G.face (H).face old (old_face_step G a b hne hm) h
  have hab : cmin G.face b ≠ cmin G.face a := by
    intro h
    exact hsep ((orbit_iff_cmin (hm_face_inj G) a b).mpr h.symm)
  have hinv (x : Fin n) : label G a b hne (G.face x)=label G a b hne x := by
    have hc := (orbit_iff_cmin (hm_face_inj H) _ _).mp (old_face_step G a b hne hm x)
    simp only [label,cmin_step (hm_face_inj G),hc]
  have hl (x : Fin (n+2)) : label G a b hne (representative G a b x)=.inl (cmin (H).face x) := by
    let y := faceProjection a b x
    have hy := faceProjection_cmin G a b hne x
    change label G a b hne (if cmin G.face y=cmin G.face a then b else y)=_
    by_cases ha : cmin G.face y=cmin G.face a
    · have hay : Orbit G.face a y := (orbit_iff_cmin (hm_face_inj G) _ _).mpr ha.symm
      have hby : Orbit (H).face (old b) (old y) :=
        orbit_trans (H).face (orbit_symm (hm_face_inj H) hm) (hold hay)
      have hb := (orbit_iff_cmin (hm_face_inj H) _ _).mp hby
      have hb' : cmin (H).face (old b)=cmin (H).face x := hb.trans hy
      simp only [if_pos ha,label,if_neg hab,hb']
    · simpa only [if_neg ha,label,if_neg ha] using
        congrArg (Sum.inl : Fin (n+2) → Sum (Fin (n+2)) Unit) hy
  have hb := cycleCount_extend_ge (H).face (hm_face_inj H) G.face
    (representative G a b) (label G a b hne) hinv hl [a] (by simp) (by
      intro x hx
      have hx' : x=a := by simpa using hx
      subst x
      exact ⟨(),by simp [label]⟩)
  simpa only [List.length_singleton] using hb

#print axioms corners_merged
#print axioms old_face_step
#print axioms face_count_drop

end CPGEdgeInsertionBridgeFaces
