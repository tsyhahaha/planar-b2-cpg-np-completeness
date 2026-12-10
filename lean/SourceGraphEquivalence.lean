import BookSourceCoreShape
import SourceGraphSoundness

/-! The full semantic equivalence for the original source CNF and the exact
augmented graph. Restricting an ambient FullDrawing gives one path per actual
graph vertex. This is not yet a planar-target or polynomial-time theorem. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
variable {nv nc no : Nat}

theorem normalized_full_B2_iff (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) :
    (S.normalized M).Satisfiable ↔
      ∃ D : CPGSATCore.FullDrawing (S.normalized M), ∀ v, (D.representation.path v).segments ≤ 3 := by
  constructor
  · rintro ⟨a,ha⟩
    exact S.exists_full_B2_of_assignment hm hlevels a ha
  · rintro ⟨D,_⟩
    exact D.source_satisfiable

#print axioms normalized_full_B2_iff

end CPGBookOccurrenceLayout.Input

namespace CPGSATCore.FullDrawing
open CPGPolyline

variable {nv nc no : Nat} {I : CPGSATCore.Instance nv nc no}

def onVertices (D : CPGSATCore.FullDrawing I) : IndexedDrawing I.FullVertex where
  path x := D.representation.path (D.embed x)
  adj := I.fullAdj
  no_loop := by
    intro x
    rw [←D.shape]
    exact D.representation.no_loop _
  adjacency := by
    intro x y hne
    rw [←D.shape]
    exact D.representation.adjacency (D.embed x) (D.embed y) (fun he => hne (D.injective he))
  edge_disjoint := by
    intro x y hne
    exact D.representation.edge_disjoint (D.embed x) (D.embed y) (fun he => hne (D.injective he))
  touch_only := by
    intro x y hne
    exact D.representation.touch_only (D.embed x) (D.embed y) (fun he => hne (D.injective he))

#print axioms onVertices

end CPGSATCore.FullDrawing

namespace CPGSourceCNF
open Complexity.SAT Complexity.Planar.Grid CPGPolyline

theorem sat_implies_full_B2 (f : CNF) (hs : Satisfiable f) :
    ∃ D : CPGSATCore.FullDrawing (normalized f), ∀ v, (D.representation.path v).segments ≤ 3 := by
  have hn := (normalized_satisfiable_iff f).mpr hs
  exact ((CPGGridSource.book (variableBound f) f.length (bits f)).normalized_full_B2_iff
    (CPGBookSource.Formula.scale_positive _ _)
    ((CPGGridSource.formula (variableBound f) f.length (bits f)).book_levels
      (Complexity.Planar.Grid.grid_pairwise (variableBound f) f.length (bits f)))).mp hn

theorem full_B2_iff_sat (f : CNF) :
    (∃ D : CPGSATCore.FullDrawing (normalized f), ∀ v, (D.representation.path v).segments ≤ 3) ↔
      Satisfiable f := by
  constructor
  · rintro ⟨D,_⟩
    exact full_drawing_implies_sat f D
  · exact sat_implies_full_B2 f

theorem exact_B2_iff_sat (f : CNF) :
    (∃ P : IndexedDrawing (normalized f).FullVertex,
      P.adj = (normalized f).fullAdj ∧ ∀ x, (P.path x).segments ≤ 3) ↔ Satisfiable f := by
  constructor
  · rintro ⟨P,hshape,_⟩
    let D : CPGSATCore.FullDrawing (normalized f) := {
      size := Fintype.card (normalized f).FullVertex
      representation := P.finite
      embed := Fintype.equivFin (normalized f).FullVertex
      injective := (Fintype.equivFin (normalized f).FullVertex).injective
      shape := by
        intro x y
        simp only [IndexedDrawing.finite,IndexedDrawing.reindex,Equiv.symm_apply_apply]
        exact congrFun (congrFun hshape x) y }
    exact full_drawing_implies_sat f D
  · intro hs
    obtain ⟨D,hb⟩ := sat_implies_full_B2 f hs
    exact ⟨D.onVertices,rfl,fun x => hb (D.embed x)⟩

#print axioms sat_implies_full_B2
#print axioms full_B2_iff_sat
#print axioms exact_B2_iff_sat

end CPGSourceCNF
