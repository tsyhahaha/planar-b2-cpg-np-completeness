import BookNodeWindows

/-! Translated local templates stay in their node windows. Templates at
different nodes are disjoint, and an actual connector misses every template
at an unrelated node. Same-node contacts remain a separate obligation. -/

set_option autoImplicit false

namespace CPGPlacedTemplateWindows
open CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths
open CPGConnectorChain CPGIntegerRouteClearance

def frame (K : Int) (v : Int × Int) : Frame where
  origin := (K*v.1,K*v.2)
  negativeX := false
  negativeY := false
  swap := false

def placedPath (K : Int) (v : Int × Int) (p : Path) : Path := (frame K v).path p

theorem trace_inside (i : Fin 6) (s : Fin 8) (p : Path)
    (hp : p ∈ CPGCoreTemplateSymmetry.paths i s) (q : Int × Int) (hq : Trace p q) :
    -20 ≤ q.1 ∧ q.1 ≤ 20 ∧ -20 ≤ q.2 ∧ q.2 ≤ 20 := by
  obtain ⟨t,ht,hq⟩ := hq
  have hm := List.of_mem_zip (a := t.1) (b := t.2) ht
  have ha := CPGCoreTemplateSymmetry.all_inside i s p hp t.1 hm.1
  have hb := CPGCoreTemplateSymmetry.all_inside i s p hp t.2 (List.mem_of_mem_tail hm.2)
  unfold onBox at hq
  omega

theorem placed_trace_near (K : Int) (v : Int × Int) (i : Fin 6) (s : Fin 8) (p : Path)
    (hp : p ∈ CPGCoreTemplateSymmetry.paths i s) (q : Int × Int)
    (hq : Trace (placedPath K v p) q) : NearPoint K 20 v q := by
  obtain ⟨r,rfl⟩ := (frame K v).surjective q
  have ht := ((frame K v).trace_map p r).mp hq
  have h := trace_inside i s p hp r ht
  simp only [NearPoint,frame,Frame.point,signed,Bool.false_eq_true,if_false]
  omega

#print axioms trace_inside
#print axioms placed_trace_near

end CPGPlacedTemplateWindows

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGVariableCyclePaths CPGPlacedTemplateWindows CPGIntegerRouteClearance

variable {nv nc no : Nat}

theorem placed_templates_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M)
    (v w : Fin no ⊕ (Fin nc ⊕ Fin no)) (hne : v ≠ w)
    (i j : Fin 6) (s t : Fin 8) (p r : Path)
    (hp : p ∈ CPGCoreTemplateSymmetry.paths i s) (hr : r ∈ CPGCoreTemplateSymmetry.paths j t)
    (q : Int × Int) :
    ¬(Trace (placedPath 10000 (S.vertexPoint M v) p) q ∧
      Trace (placedPath 10000 (S.vertexPoint M w) r) q) := by
  rintro ⟨ha,hb⟩
  exact S.vertex_windows_disjoint hm hlevels (by decide : (0:Int) ≤ 20) (by decide)
    v w hne q ⟨placed_trace_near _ _ i s p hp q ha,placed_trace_near _ _ j t r hr q hb⟩

theorem connector_unrelated_template_disjoint (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (v : Fin no ⊕ (Fin nc ⊕ Fin no))
    (hv : v ≠ .inl (S.incidenceVariable M e)) (hc : v ≠ .inr (S.incidenceClause e))
    (i : Fin 5) (j : Fin 6) (s : Fin 8) (p : Path)
    (hp : p ∈ CPGCoreTemplateSymmetry.paths j s) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path i) q ∧
      Trace (placedPath 10000 (S.vertexPoint M v) p) q) := by
  rintro ⟨ht,hp'⟩
  have hnear := placed_trace_near 10000 (S.vertexPoint M v) j s p hp q hp'
  have h21 : NearPoint 10000 21 (S.vertexPoint M v) q := by
    unfold NearPoint at hnear ⊢
    omega
  exact S.connector_avoids_other_nodes hm hlevels a ha e v hv hc i q ⟨ht,h21⟩

#print axioms placed_templates_disjoint
#print axioms connector_unrelated_template_disjoint

end CPGBookOccurrenceLayout.Input
