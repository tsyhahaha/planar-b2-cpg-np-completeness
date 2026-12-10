import SourceOriginalCorePlanarity
import SATFullPlanarity
import SourceGraphEquivalence
import DrawingCompleteness
import FullDegreeBound

/-! Unified single-closure theorem for the full CNF-to-planar-B2-CPG reduction,
combining full target-graph planarity (for every f : CNF, both YES and NO
instances), simplicity, maximum degree at most 10, exact two-way B2-CPG
equivalence, and exact equivalence with a bounded [0, 4N]^2 coordinate
certificate accepted by the computable `drawingCheck` verifier. -/

set_option autoImplicit false

namespace CPGSourceCNF
open Complexity Complexity.SAT CPGAttachmentFamilyShape CPGPolyline CPGCoordinateCertificate

noncomputable def fullCard (f : CNF) : Nat :=
  Fintype.card (normalized f).FullVertex

noncomputable def fullEquiv (f : CNF) : (normalized f).FullVertex ≃ Fin (fullCard f) :=
  Fintype.equivFin (normalized f).FullVertex

noncomputable def fullEdgeList (f : CNF) : List (Nat × Nat) :=
  (Finset.univ.filter (fun p : Fin (fullCard f) × Fin (fullCard f) =>
    p.1.val < p.2.val ∧
      (normalized f).fullAdj ((fullEquiv f).symm p.1) ((fullEquiv f).symm p.2) = true)).toList.map
    (fun p => (p.1.val, p.2.val))

theorem drawingAdj_fullEdgeList (f : CNF) (u v : Fin (fullCard f)) :
    drawingAdj (fullCard f) (fullEdgeList f) u v =
      (normalized f).fullAdj ((fullEquiv f).symm u) ((fullEquiv f).symm v) := by
  by_cases huv : u = v
  · subst huv
    simp [drawingAdj, (normalized f).full_no_loop]
  · have hmem : ∀ a b : Fin (fullCard f),
        (a.val, b.val) ∈ fullEdgeList f ↔
          a.val < b.val ∧
            (normalized f).fullAdj ((fullEquiv f).symm a) ((fullEquiv f).symm b) = true := by
      intro a b
      simp only [fullEdgeList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hlt, hadj⟩, hpair⟩
        have hx : x = a := Fin.ext (Prod.mk.inj hpair).1
        have hy : y = b := Fin.ext (Prod.mk.inj hpair).2
        subst hx hy
        exact ⟨hlt, hadj⟩
      · intro h
        exact ⟨(a, b), h, rfl⟩
    apply Bool.eq_iff_iff.mpr
    simp only [drawingAdj, huv, ↓reduceIte, List.contains_iff_mem]
    rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
    · rw [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]
      rw [hmem u v]
      exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
    · rw [Nat.min_eq_right hgt.le, Nat.max_eq_left hgt.le]
      rw [hmem v u]
      rw [(normalized f).full_symmetric ((fullEquiv f).symm v) ((fullEquiv f).symm u)]
      exact ⟨fun h => h.2, fun h => ⟨hgt, h⟩⟩

theorem actual_full_planar (f : CNF) :
    ∃ es : List ((normalized f).FullVertex × (normalized f).FullVertex),
      Realizes es (normalized f).fullAdj ∧ PlanarGraph es := by
  apply (normalized f).full_planar_of_core
  obtain ⟨es, hp, hs⟩ := actual_core_planar f
  exact ⟨es, hs, hp⟩

theorem sat_iff_bounded_certificate (f : CNF) :
    Satisfiable f ↔
      ∃ ps : List Path,
        ps.length = fullCard f ∧
          drawingCheck ps (fullEdgeList f) = true ∧
            ∀ p ∈ ps, ∀ q ∈ p,
              0 ≤ q.1 ∧ q.1 ≤ 4 * (fullCard f : Int) ∧ 0 ≤ q.2 ∧ q.2 ≤ 4 * (fullCard f : Int) := by
  rw [← b2_iff_bounded_certificate (fullCard f) (fullEdgeList f)]
  rw [← exact_B2_iff_sat f]
  constructor
  · rintro ⟨P, hshape, hb⟩
    refine ⟨P.reindex (fullEquiv f).symm, ?_, fun v => hb ((fullEquiv f).symm v)⟩
    funext u v
    change P.adj ((fullEquiv f).symm u) ((fullEquiv f).symm v) =
      drawingAdj (fullCard f) (fullEdgeList f) u v
    rw [hshape, drawingAdj_fullEdgeList]
  · rintro ⟨R, hshape, hb⟩
    refine ⟨{ path := fun x => R.path (fullEquiv f x),
              adj := (normalized f).fullAdj,
              no_loop := fun x => by
                have := R.no_loop (fullEquiv f x)
                rw [hshape, drawingAdj_fullEdgeList, Equiv.symm_apply_apply] at this
                exact this,
              adjacency := fun x y hne => by
                have hne' : fullEquiv f x ≠ fullEquiv f y := fun h => hne ((fullEquiv f).injective h)
                have := R.adjacency (fullEquiv f x) (fullEquiv f y) hne'
                rw [hshape, drawingAdj_fullEdgeList, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
                exact this,
              edge_disjoint := fun x y hne =>
                R.edge_disjoint (fullEquiv f x) (fullEquiv f y) (fun h => hne ((fullEquiv f).injective h)),
              touch_only := fun x y hne =>
                R.touch_only (fullEquiv f x) (fullEquiv f y) (fun h => hne ((fullEquiv f).injective h)) },
            rfl, fun x => hb (fullEquiv f x)⟩

theorem exact_full_B2_planar_reduction (f : CNF) :
    (∀ x : (normalized f).FullVertex, (normalized f).fullAdj x x = false) ∧
    (∀ x y : (normalized f).FullVertex, (normalized f).fullAdj x y = (normalized f).fullAdj y x) ∧
    (∀ x : (normalized f).FullVertex,
      (Finset.univ.filter (fun y => (normalized f).fullAdj x y = true)).card ≤ 10) ∧
    (∃ es : List ((normalized f).FullVertex × (normalized f).FullVertex),
      Realizes es (normalized f).fullAdj ∧ PlanarGraph es) ∧
    ((∃ P : IndexedDrawing (normalized f).FullVertex,
      P.adj = (normalized f).fullAdj ∧ ∀ x, (P.path x).segments ≤ 3) ↔ Satisfiable f) ∧
    (Satisfiable f ↔
      ∃ ps : List Path,
        ps.length = fullCard f ∧
          drawingCheck ps (fullEdgeList f) = true ∧
            ∀ p ∈ ps, ∀ q ∈ p,
              0 ≤ q.1 ∧ q.1 ≤ 4 * (fullCard f : Int) ∧ 0 ≤ q.2 ∧ q.2 ≤ 4 * (fullCard f : Int)) :=
  ⟨(normalized f).full_no_loop,
   (normalized f).full_symmetric,
   (normalized f).full_degree_le_ten,
   actual_full_planar f,
   exact_B2_iff_sat f,
   sat_iff_bounded_certificate f⟩

#print axioms actual_full_planar
#print axioms sat_iff_bounded_certificate
#print axioms exact_full_B2_planar_reduction

end CPGSourceCNF
