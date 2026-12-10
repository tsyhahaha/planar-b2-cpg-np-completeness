import NormalizedIncidenceNodeCounts

/-! Each old face survives occurrence normalization, and each old variable
cycle supplies a separate inner face. These are distinguished by invariant
labels on the explicit face permutation, including singleton cycles. -/

set_option autoImplicit false

namespace CPGNormalizedIncidenceFaceCounts
open Complexity Complexity.Planar CPGPlanarMapTransfer CPGPlanarNodeOrbits
open CPGNormalizedIncidenceRotation CPGNormalizedIncidenceNodeCounts

variable {n : Nat} (P C : Equiv.Perm (Fin n))
local notation "G" => sourceMap P C
local notation "H" => expandedMap P C

def old (d : Fin (n*2)) : Fin (n*6) :=
  let r := finProdFinEquiv.symm d
  dart r.1 ⟨r.2.val,by have := r.2.isLt; omega⟩

@[simp] theorem old_dart (o : Fin n) (s : Fin 2) :
    old (dart o s)=dart o ⟨s.val,by have := s.isLt; omega⟩ := by simp [old,dart]

noncomputable def faceLabel (d : Fin (n*6)) : Fin (n*2) ⊕ Fin n :=
  let r := finProdFinEquiv.symm d
  ![Sum.inl (cmin (G).face (dart r.1 0)),Sum.inl (cmin (G).face (dart r.1 1)),
    Sum.inl (cmin (G).face (dart r.1 1)),Sum.inr (cmin P r.1),
    Sum.inl (cmin (G).face (dart r.1 1)),Sum.inr (cmin P r.1)] r.2

theorem face_zero_min (o : Fin n) :
    cmin (G).face (dart (C.symm o) 1)=cmin (G).face (dart o 0) := by
  have h := cmin_step (hm_face_inj G) (dart o 0)
  simpa [sourceMap,sourceFace,lift,dart] using h

theorem face_one_min (o : Fin n) :
    cmin (G).face (dart (P o) 0)=cmin (G).face (dart o 1) := by
  have h := cmin_step (hm_face_inj G) (dart o 1)
  simpa [sourceMap,sourceFace,lift,dart] using h

theorem faceLabel_step (d : Fin (n*6)) : faceLabel P C ((H).face d)=faceLabel P C d := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  have hp : cmin P (P.symm o)=cmin P o := by
    simpa only [Equiv.apply_symm_apply] using (cmin_step P.injective (P.symm o)).symm
  fin_cases s <;> simp [faceLabel,expandedMap,expandedFace,lift,dart]
  · exact face_zero_min P C o
  · exact hp
  · exact face_one_min P C o

theorem expanded_faces_ge : cycleCount (G).face+cycleCount P ≤ cycleCount (H).face := by
  let roots := (List.finRange n).filter (CycleMin P)
  let extra := roots.map (fun o => dart o (3:Fin 6))
  have hl : ∀ d, faceLabel P C (old d)=Sum.inl (cmin (G).face d) := by
    intro d
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
    fin_cases s <;> simp [old,faceLabel,dart]
  have he : extra.map (faceLabel P C)=roots.map Sum.inr := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro o ho
    have hm := (cmin_eq_iff P.injective o).mpr (List.mem_filter.mp ho).2
    simp [faceLabel,dart,hm]
  have hd : (extra.map (faceLabel P C)).Nodup := by
    rw [he]
    exact ((List.nodup_finRange n).filter _).map Sum.inr_injective
  have hn : ∀ d ∈ extra, ∃ x, faceLabel P C d=Sum.inr x := by
    intro d hd
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨cmin P o,by simp [faceLabel,dart]⟩
  have hb := cycleCount_extend_ge (G).face (hm_face_inj G) (H).face old
    (faceLabel P C) (faceLabel_step P C) hl extra hd hn
  simpa only [extra,roots,List.length_map,←List.countP_eq_length_filter,cycleCount_eq] using hb

#print axioms faceLabel_step
#print axioms expanded_faces_ge

end CPGNormalizedIncidenceFaceCounts
