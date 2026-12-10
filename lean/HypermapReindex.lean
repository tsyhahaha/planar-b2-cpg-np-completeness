import MapCountCover

/-! Relabel all darts by a bijection. Cycle counts, component counts and
planarity are preserved; no graph-vertex labels are changed by this operation.
-/

set_option autoImplicit false

namespace CPGHypermapReindex
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits CPGMapCountReflection CPGMapCountCover

variable {n m : Nat}

def perm (e : Fin m ≃ Fin n) (p : Fin n → Fin n) (x : Fin m) : Fin m := e.symm (p (e x))

theorem iterate_perm (e : Fin m ≃ Fin n) (p : Fin n → Fin n) (k : Nat) (x : Fin m) :
    iterate (perm e p) k x=e.symm (iterate p k (e x)) := by
  induction k generalizing x with
  | zero => simp [iterate]
  | succ k ih => simp [iterate,ih,perm]

theorem orbit_perm (e : Fin m ≃ Fin n) (p : Fin n → Fin n) (x y : Fin m) :
    Orbit (perm e p) x y ↔ Orbit p (e x) (e y) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by simpa only [iterate_perm,Equiv.apply_symm_apply] using congrArg e h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [iterate_perm,h,Equiv.symm_apply_apply]⟩

theorem cycles_eq (e : Fin m ≃ Fin n) (p : Fin n → Fin n) (hp : Function.Injective p) :
    cycleCount (perm e p)=cycleCount p := by
  have hq : Function.Injective (perm e p) := e.symm.injective.comp (hp.comp e.injective)
  apply Nat.le_antisymm
  · apply cycles_le_of_reflect (perm e p) p hq hp e
    intro x y h
    exact (orbit_perm e p x y).mpr h
  · apply cycles_le_of_reflect p (perm e p) hp hq e.symm
    intro x y h
    simpa only [Equiv.apply_symm_apply] using (orbit_perm e p (e.symm x) (e.symm y)).mp h

def reindex (G : Hypermap n) (e : Fin m ≃ Fin n) : Hypermap m where
  edge := perm e G.edge
  node := perm e G.node
  face := perm e G.face
  edgeK x := by simp [perm,G.edgeK]

theorem components_eq (G : Hypermap n) (e : Fin m ≃ Fin n) :
    (reindex G e).componentCount=G.componentCount := by
  let H := reindex G e
  apply Nat.le_antisymm
  · apply components_le_of_cover G H e.symm e
    · intro x y h
      rcases h with rfl|rfl|rfl
      · exact reach_step H (Or.inl (by simp [H,reindex,perm]))
      · exact reach_step H (Or.inr (Or.inl (by simp [H,reindex,perm])))
      · exact reach_step H (Or.inr (Or.inr (by simp [H,reindex,perm])))
    · intro x
      simpa only [Equiv.symm_apply_apply] using reach_refl H x
  · apply components_le_of_cover H G e e.symm
    · intro x y h
      rcases h with rfl|rfl|rfl
      · exact reach_step G (Or.inl (by simp [H,reindex,perm]))
      · exact reach_step G (Or.inr (Or.inl (by simp [H,reindex,perm])))
      · exact reach_step G (Or.inr (Or.inr (by simp [H,reindex,perm])))
    · intro x
      simpa only [Equiv.apply_symm_apply] using reach_refl G x

theorem planar_iff (G : Hypermap n) (e : Fin m ≃ Fin n) : (reindex G e).Planar ↔ G.Planar := by
  have hsize : m=n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [Complexity.Planar.planar_iff,Complexity.Planar.planar_iff,components_eq]
  unfold Hypermap.eulerRhs
  change 2*G.componentCount+m ≤ cycleCount (perm e G.edge)+cycleCount (perm e G.node)+cycleCount (perm e G.face)+1 ↔ _
  rw [cycles_eq e G.edge (hm_edge_inj G),cycles_eq e G.node (hm_node_inj G),
    cycles_eq e G.face (hm_face_inj G),hsize]

#print axioms cycles_eq
#print axioms components_eq
#print axioms planar_iff

end CPGHypermapReindex
