import SourceCompressedCore
import OwnedSubdivisionState

/-! The actual fully assembled source is a fixed-label subdivision state.
Every represented endpoint is active; every connector position 2/3/4 is a
fresh label. Original dart indices and their endpoints are preserved. -/

set_option autoImplicit false

namespace CPGSourceSubdivisionInitial
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)

include h in
theorem adj_iff (u v : (F.satInput.normalized P).Vertex) :
    S.toSubdivision.Adj u v ↔ CPGSourceCompressedCore.Adj F P u v := by
  rw [S.subdivision_adj_iff]
  exact CPGSourceCompressedCore.edge_iff F P C hc hg h u v

include h in
theorem label_active (x : Fin S.n) : CPGCorePatchCoverage.Active (F.satInput.normalized P) (S.toSubdivision.label x) := by
  have he := (adj_iff F P C hc hg h _ _).mp (show S.toSubdivision.Adj
    (S.toSubdivision.label x) (S.toSubdivision.label (S.map.edge x)) from ⟨x,rfl,rfl⟩)
  rcases he with ⟨r,⟨hu,_⟩|⟨hu,_⟩⟩|⟨ha,_,_⟩
  · rw [←hu]
    simp [CPGCorePatchCoverage.Active,CPGSATCore.Instance.connector]
  · rw [←hu]
    simp [CPGCorePatchCoverage.Active,CPGSATCore.Instance.connector]
  · exact ha

def fresh (r : Fin (occurrenceCount f*3)) (i : Fin 3) : (F.satInput.normalized P).Vertex :=
  (F.satInput.normalized P).connector r ⟨i.val+2,by have := i.isLt; omega⟩

include h in
theorem fresh_unused (x : Fin S.n) (r : Fin (occurrenceCount f*3)) (i : Fin 3) :
    S.toSubdivision.label x≠fresh F P r i := by
  intro he
  have hh := label_active F P C hc hg h x
  rw [he] at hh
  simp only [fresh,CPGSATCore.Instance.connector,CPGCorePatchCoverage.Active] at hh
  have := i.isLt
  omega

theorem fresh_injective : Function.Injective (fun p : Fin (occurrenceCount f*3) × Fin 3 => fresh F P p.1 p.2) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  simp only [fresh,CPGSATCore.Instance.connector,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
  refine Prod.ext he.1 ?_
  apply Fin.ext
  change i.val=j.val
  have hh := congrArg Fin.val he.2
  change i.val+2=j.val+2 at hh
  omega

theorem original_label (x : Fin (occurrenceCount f*6)) :
    S.toSubdivision.label (h.initialDart x)=CPGSourceIncidenceTargets.endpoint F P x := by
  apply (S.subdivision_label_iff _ _).mpr
  exact (h.final_initial_end x).trans
    (congrArg Sum.inr (CPGSourceIncidenceTargets.actual_source_target F P C hc hg x))

theorem original_nonfixed (x : Fin (occurrenceCount f*6)) :
    h.initialDart x≠S.toSubdivision.map.node (h.initialDart x) :=
  (h.final_original_nonfixed x).symm

#print axioms adj_iff
#print axioms label_active
#print axioms fresh_unused
#print axioms fresh_injective
#print axioms original_label
#print axioms original_nonfixed

end CPGSourceSubdivisionInitial
