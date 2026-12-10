import BookCorePaths
import CoordinateTransport

/-! Pair-check symmetry, disjoint-pair safety, and exact safety of local
template blocks and internal connector chains. These support assembly of
the actual global drawing certificate. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate
open CPGVariableCyclePaths CPGSegmentDirections

theorem checked_intersection_comm (s t : Segment) (hs : axial s = true) (ht : axial t = true) :
    intersection s t = intersection t s := by
  cases hi : intersection s t with
  | none =>
      exact (intersection_of_disjoint t s ht hs
        (fun q hq => intersection_none s t hs ht hi q hq.symm)).symm
  | point q =>
      exact (intersection_of_single t s ht hs q
        ((intersection_point_iff s t hs ht q hi q).mpr rfl).symm
        (fun r hr hp => (intersection_point_iff s t hs ht q hi r).mp ⟨hp,hr⟩)).symm
  | overlap =>
      cases hj : intersection t s with
      | overlap => rfl
      | none =>
          obtain ⟨q,d,hd,he⟩ := overlap_common_direction s t hs ht hi
          exact False.elim (intersection_none t s ht hs hj q
            ⟨(Finset.mem_filter.mp he).2.1,(Finset.mem_filter.mp hd).2.1⟩)
      | point q =>
          have hh := intersection_of_single s t hs ht q
            ((intersection_point_iff t s ht hs q hj q).mpr rfl).symm
            (fun r hr hp => (intersection_point_iff t s ht hs q hj r).mp ⟨hp,hr⟩)
          rw [hi] at hh
          contradiction

theorem checked_pairSafe_reverse (p q : Path) (hp : pathCheck p = true) (hq : pathCheck q = true)
    (h : pairSafe p q = true) : pairSafe q p = true := by
  simp only [pairSafe,List.all_eq_true] at h ⊢
  intro s hs t ht
  have hh := h t ht s hs
  rw [checked_intersection_comm t s (pathCheck_axial hp t ht) (pathCheck_axial hq s hs)] at hh
  cases hi : intersection s t <;>
    simpa only [hi,List.contains_iff_mem,List.mem_append,or_comm] using hh

theorem pairSafe_of_disjoint (p q : Path) (hp : pathCheck p = true) (hq : pathCheck q = true)
    (hd : ∀ r, ¬(Trace p r ∧ Trace q r)) : pairSafe p q = true :=
  pairSafe_of_singleton p q hp hq (0,0)
    (fun r hr hs => False.elim (hd r ⟨hr,hs⟩))
    (fun r hr hs => False.elim (hd r ⟨hr,hs⟩))

theorem drawing_pairSafe_any {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) (v w : Fin ps.length) (hne : v ≠ w) :
    pairSafe (ps.getD v.val []) (ps.getD w.val []) = true := by
  have hv : v.val ≠ w.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hv with hh|hh
  · exact (drawing_pair h v w hh).1
  · exact checked_pairSafe_reverse _ _ (drawing_path h w) (drawing_path h v) (drawing_pair h w v hh).1

#print axioms checked_intersection_comm
#print axioms checked_pairSafe_reverse
#print axioms pairSafe_of_disjoint
#print axioms drawing_pairSafe_any

end CPGCoordinateCertificate

namespace CPGPlacedTemplateWindows
open CPGCoordinateCertificate CPGConnectorChain

def translation (K : Int) (v : Int × Int) : IncreasingCoordinates :=
  IncreasingCoordinates.affine 1 1 (K*v.1) (K*v.2) (by decide) (by decide)

theorem placedPath_translation (K : Int) (v : Int × Int) (p : Path) :
    placedPath K v p = (translation K v).path p := by
  simp only [placedPath,Frame.path,IncreasingCoordinates.path]
  apply List.map_congr_left
  intro q hq
  simp [frame,Frame.point,signed,translation,IncreasingCoordinates.affine,IncreasingCoordinates.point,Int.add_comm]

theorem templatePath_pairSafe (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8)
    (j w : Fin (CPGCoreTemplateSymmetry.paths i s).length) (hne : j ≠ w) :
    pairSafe (templatePath K v i s j.val) (templatePath K v i s w.val) = true := by
  have hc := CPGCoreTemplateSymmetry.all_valid i s
  have hj := CPGEndpointSegmentIsolation.checked_length _ (drawing_path hc j)
  have hw := CPGEndpointSegmentIsolation.checked_length _ (drawing_path hc w)
  have nj : (CPGCoreTemplateSymmetry.paths i s).getD j.val [] ≠ [] := by intro he; rw [he] at hj; simp at hj
  have nw : (CPGCoreTemplateSymmetry.paths i s).getD w.val [] ≠ [] := by intro he; rw [he] at hw; simp at hw
  simp only [templatePath,placedPath_translation]
  rw [(translation K v).pairSafe_map _ _ nj nw]
  exact drawing_pairSafe_any hc j w hne

#print axioms templatePath_pairSafe

end CPGPlacedTemplateWindows

namespace CPGConnectorChain.Data
open CPGCoordinateCertificate CPGVariableCyclePaths

theorem pairSafe_ordered (C : CPGConnectorChain.Data) (h : C.Valid) (i j : Fin 5) (hij : i.val < j.val) :
    pairSafe (C.path i) (C.path j) = true := by
  apply pairSafe_of_singleton _ _ (h.checked i) (h.checked j) (C.node j.castSucc)
  · intro q hi hj
    exact ((h.contact i j hij q).mp ⟨hi,hj⟩).2
  · intro q hi hj
    obtain ⟨hn,rfl⟩ := (h.contact i j hij q).mp ⟨hi,hj⟩
    left
    have he : j.castSucc = (⟨i.val+1,by omega⟩ : Fin 6) := Fin.ext hn
    rw [he]
    simp [path,ends]

theorem pairSafe_any (C : CPGConnectorChain.Data) (h : C.Valid) (i j : Fin 5) (hne : i ≠ j) :
    pairSafe (C.path i) (C.path j) = true := by
  have hv : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hv with hh|hh
  · exact C.pairSafe_ordered h i j hh
  · exact checked_pairSafe_reverse _ _ (h.checked j) (h.checked i) (C.pairSafe_ordered h j i hh)

#print axioms pairSafe_any

end CPGConnectorChain.Data
