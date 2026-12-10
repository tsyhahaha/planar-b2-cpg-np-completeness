import BookLocalPaths
import ScaledFreeWindow

/-! Interpret the checked finite-template free endpoints as raw trace
statements, and preserve their actual final endpoint under placement. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate
open CPGVariableCyclePaths CPGScaledFreeWindow CPGSegmentDirections

theorem checked_shortEnd (p : Path) (hp : pathCheck p = true) (hs : p.length ≤ 3) :
    ShortEnd p (p.getD (p.length-2) (0,0)) (p.getLastD (0,0)) := by
  have hl := CPGEndpointSegmentIsolation.checked_length p hp
  rcases CPGRouteSubdivision.short_list_cases p hl.1 (by omega) with
    ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a,rfl⟩
  · simp at hs

theorem checked_last_trace (p : Path) (hp : pathCheck p = true) : Trace p (p.getLastD (0,0)) := by
  have hl := CPGEndpointSegmentIsolation.checked_length p hp
  rcases CPGRouteSubdivision.short_list_cases p hl.1 hl.2 with
    ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  · exact ⟨(a,b),by simp [segments],by simp [onBox]⟩
  · exact ⟨(b,c),by simp [segments],by simp [onBox]⟩
  · exact ⟨(c,d),by simp [segments],by simp [onBox]⟩

theorem lastFree_trace (ps : List Path) (v : Nat) (h : CPGCorePortGeometry.lastFree ps v = true)
    (w : Fin ps.length) (hne : w.val ≠ v) :
    ¬Trace (ps.getD w.val []) ((ps.getD v []).getLastD (0,0)) := by
  rintro ⟨s,hs,hp⟩
  have hw := List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt)
  have yes : (segments (ps.getD w.val [])).any (onSegment ((ps.getD v []).getLastD (0,0))) = true :=
    List.any_eq_true.mpr ⟨s,hs,(onSegment_iff _ _).mpr hp⟩
  simp only [yes,Bool.not_true,Bool.or_false,beq_iff_eq] at hw
  exact hne hw

#print axioms checked_shortEnd
#print axioms checked_last_trace
#print axioms lastFree_trace

end CPGCoordinateCertificate

namespace CPGConnectorChain.Frame
open CPGCoordinateCertificate

theorem checked_last_map (F : Frame) (p : Path) (hp : pathCheck p = true) :
    (F.path p).getLastD (0,0) = F.point (p.getLastD (0,0)) := by
  have hl := CPGEndpointSegmentIsolation.checked_length p hp
  rcases CPGRouteSubdivision.short_list_cases p hl.1 hl.2 with
    ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩ <;> rfl

end CPGConnectorChain.Frame

namespace CPGPlacedTemplateWindows
open CPGCoordinateCertificate CPGCorePortGeometry CPGVariableCyclePaths CPGConnectorChain

theorem templatePath_last_eq (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (w : Fin (CPGCoreTemplateSymmetry.paths i s).length) :
    (templatePath K v i s w.val).getLastD (0,0) =
      (frame K v).point (((CPGCoreTemplateSymmetry.paths i s).getD w.val []).getLastD (0,0)) :=
  (frame K v).checked_last_map _ (drawing_path (CPGCoreTemplateSymmetry.all_valid i s) w)

theorem templatePath_last_free (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (j w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (hf : lastFree (CPGCoreTemplateSymmetry.paths i s) j.val = true) (hne : w.val ≠ j.val) :
    ¬Trace (templatePath K v i s w.val) ((templatePath K v i s j.val).getLastD (0,0)) := by
  rw [templatePath_last_eq K v i s j]
  intro ht
  exact lastFree_trace _ j.val hf w hne (((frame K v).trace_map _ _).mp ht)

theorem listed_lastFree (i : Fin 6) (s : Fin 8) (j : Nat)
    (hj : j ∈ CPGLocalCoreTemplates.freeVertices i) :
    lastFree (CPGCoreTemplateSymmetry.paths i s) j = true :=
  List.all_eq_true.mp (CPGCoreTemplateSymmetry.all_free i s) j hj

theorem variable_rim_listed : ∀ i : Fin 4, ∀ w : Fin 4,
    w.val ∈ CPGLocalCoreTemplates.freeVertices ⟨i.val,by omega⟩ := by decide

theorem clause_core_listed : ∀ i : Fin 2, ∀ w : Fin 6,
    w.val ∈ CPGLocalCoreTemplates.freeVertices ⟨i.val+4,by omega⟩ := by decide

#print axioms templatePath_last_eq
#print axioms templatePath_last_free
#print axioms variable_rim_listed
#print axioms clause_core_listed

end CPGPlacedTemplateWindows
