import LocalStubSeparation
import ConnectorWindowTransport

/-! An allowed port stub meets exactly its designated template path, and
only at the specified tip. The tip is an endpoint of at least one path.
These are pointwise statements, including both contact and noncontact cases. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGLocalConnectorStubs
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGCorePortGeometry CPGVariableCyclePaths
open CPGSegmentDirections CPGPlacedTemplateWindows CPGConnectorChain

theorem long_exit_clear : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    exitCheck (CPGCoreTemplateSymmetry.paths i s) (term i j) (tip i j s) (outer i j s) = true := by decide

theorem tip_check : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    (segments ((CPGCoreTemplateSymmetry.paths i s).getD (term i j) [])).any (onSegment (tip i j s)) = true := by decide

theorem template_tip (i : Fin 6) (j : Fin 3) (s : Fin 8) :
    Trace ((CPGCoreTemplateSymmetry.paths i s).getD (term i j) []) (tip i j s) := by
  obtain ⟨t,ht,hq⟩ := List.any_eq_true.mp (tip_check i j s)
  exact ⟨t,ht,(onSegment_iff _ _).mp hq⟩

theorem stub_tip (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3) :
    Trace (stub i j s mode) (tip i j s) := by
  unfold stub
  split_ifs
  all_goals refine ⟨(outer i j s,tip i j s),by simp [segments],by simp [onBox]⟩

theorem exitCheck_trace {ps : List Path} {es : List (Nat × Nat)} (valid : drawingCheck ps es = true)
    (v : Nat) (p r : Int × Int) (hexit : exitCheck ps v p r = true)
    (w : Fin ps.length) (q : Int × Int) (hq : onBox p r q) (hw : Trace (ps.getD w.val []) q) :
    w.val = v ∧ q = p :=
  exitCheck_sound valid v p r hexit w q hq ((drawingWitness valid w).trace_iff q |>.mpr hw)

theorem stub_template_intersection (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3)
    (ha : mode = 0 ∨ value i j = true) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) :
    (Trace (stub i j s mode) q ∧ Trace ((CPGCoreTemplateSymmetry.paths i s).getD w.val []) q) ↔
      w.val = term i j ∧ q = tip i j s := by
  constructor
  · rintro ⟨hs,hw⟩
    by_cases hm : mode = 0
    · simp only [stub,if_pos hm,CPGCanonicalConnector.Shape.trace_two] at hs
      exact exitCheck_trace (CPGCoreTemplateSymmetry.all_valid i s) _ _ _ (long_exit_clear i j s) w q
        (by simpa only [onBox,min_comm,max_comm] using hs) hw
    · simp only [stub,if_neg hm,CPGCanonicalConnector.Shape.trace_three] at hs
      rcases hs with hs|hs
      · exact exitCheck_trace (CPGCoreTemplateSymmetry.all_valid i s) _ _ _ (long_exit_clear i j s) w q
          (by simpa only [onBox,min_comm,max_comm] using hs) hw
      · exact exitCheck_trace (CPGCoreTemplateSymmetry.all_valid i s) _ _ _
          (one_tails_clear i j s (decide (mode = 2)) (ha.resolve_left hm)) w q hs hw
  · rintro ⟨hw,rfl⟩
    exact ⟨stub_tip i j s mode,by simpa only [hw] using template_tip i j s⟩

theorem stub_template_touch (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3)
    (ha : mode = 0 ∨ value i j = true) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) (hq : Trace (stub i j s mode) q)
    (hw : Trace ((CPGCoreTemplateSymmetry.paths i s).getD w.val []) q) :
    q ∈ ends (stub i j s mode) ∨ q ∈ ends ((CPGCoreTemplateSymmetry.paths i s).getD w.val []) := by
  obtain ⟨he,rfl⟩ := (stub_template_intersection i j s mode ha w q).mp ⟨hq,hw⟩
  by_cases hm : mode = 0
  · exact Or.inl (by simp [stub,hm,ends])
  · have hl := (one_endpoint_free i j s (ha.resolve_left hm)).1
    right
    rw [he]
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false]
    right
    rw [List.getLastD_eq_getLast?,hl]
    rfl

theorem placed_stub_template_intersection (K : Int) (v : Int × Int)
    (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3)
    (ha : mode = 0 ∨ value i j = true) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) :
    (Trace (placedPath K v (stub i j s mode)) q ∧
      Trace (placedPath K v ((CPGCoreTemplateSymmetry.paths i s).getD w.val [])) q) ↔
      w.val = term i j ∧ q = (frame K v).point (tip i j s) := by
  obtain ⟨r,rfl⟩ := (frame K v).surjective q
  simpa only [placedPath,(frame K v).trace_map,(frame K v).injective.eq_iff] using
    stub_template_intersection i j s mode ha w r

theorem placed_stub_template_touch (K : Int) (v : Int × Int)
    (i : Fin 6) (j : Fin 3) (s : Fin 8) (mode : Fin 3)
    (ha : mode = 0 ∨ value i j = true) (w : Fin (CPGCoreTemplateSymmetry.paths i s).length)
    (q : Int × Int) (hq : Trace (placedPath K v (stub i j s mode)) q)
    (hw : Trace (placedPath K v ((CPGCoreTemplateSymmetry.paths i s).getD w.val [])) q) :
    q ∈ ends (placedPath K v (stub i j s mode)) ∨
      q ∈ ends (placedPath K v ((CPGCoreTemplateSymmetry.paths i s).getD w.val [])) := by
  have hlen := drawing_path (CPGCoreTemplateSymmetry.all_valid i s) w
  simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hlen
  have hslen : 2 ≤ (stub i j s mode).length ∧ (stub i j s mode).length ≤ 4 := by
    unfold stub
    split_ifs <;> simp
  obtain ⟨r,rfl⟩ := (frame K v).surjective q
  simp only [placedPath,(frame K v).trace_map] at hq hw
  simpa only [placedPath,(frame K v).ends_map _ hslen,(frame K v).ends_map _ hlen.1.1] using
    stub_template_touch i j s mode ha w r hq hw

#print axioms long_exit_clear
#print axioms template_tip
#print axioms stub_template_intersection
#print axioms stub_template_touch
#print axioms placed_stub_template_intersection
#print axioms placed_stub_template_touch

end CPGLocalConnectorStubs
