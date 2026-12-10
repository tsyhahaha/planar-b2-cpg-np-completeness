import BookConnectorChains
import EndpointSegmentIsolation

/-! Every node of a satisfied book instance has an actual incidence.
Consequently an incidence tube meets no unrelated node window. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths
open CPGIntegerRouteClearance CPGRoutePerturbation CPGRouteSubdivision

variable {nv nc no : Nat}

theorem short_trace_endpoints (p : Path) (hlo : 2 ≤ p.length) (hhi : p.length ≤ 4) :
    Trace p (p.headD (0,0)) ∧ Trace p (p.getLastD (0,0)) := by
  rcases short_list_cases p hlo hhi with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  all_goals simp [Trace,segments,onBox]

theorem incidence_endpoint_trace (S : Input nv nc no) (M : Int) (e : Incidence no) :
    Trace (S.incidencePath M e) (S.vertexPoint M (.inl (S.incidenceVariable M e))) ∧
    Trace (S.incidencePath M e) (S.vertexPoint M (.inr (S.incidenceClause e))) := by
  have h := S.incidence_endpoints M e
  have ht := short_trace_endpoints (S.incidencePath M e) h.2.2.1 h.2.2.2
  simpa only [h.1,h.2.1,vertexPoint] using ht

theorem vertex_has_incidence (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (v : Fin no ⊕ (Fin nc ⊕ Fin no)) :
    ∃ e, v = .inl (S.incidenceVariable M e) ∨ v = .inr (S.incidenceClause e) := by
  rcases v with o|c
  · exact ⟨.inl o,Or.inl rfl⟩
  · obtain ⟨e,hc,_⟩ := S.zero_port_occupied M a ha c
    exact ⟨e,Or.inr (congrArg Sum.inr hc.symm)⟩

theorem trace_window_in_tube (S : Input nv nc no) (M : Int) {K R : Int} (hK : 0 ≤ K)
    (e : Incidence no) (p q : Int × Int) (hp : Trace (S.incidencePath M e) p)
    (hq : NearPoint K R p q) : S.incidenceTube M K R e q := by
  obtain ⟨s,hs,hp⟩ := hp
  exact ⟨s,hs,nearPoint_in_tube hK s.1 s.2 p q hp hq⟩

theorem incidenceTube_near_vertex (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (a : Fin no → Bool) (ha : S.Satisfies M a) (e : Incidence no)
    (v : Fin no ⊕ (Fin nc ⊕ Fin no)) (q : Int × Int)
    (ht : S.incidenceTube M K R e q) (hv : NearPoint K R (S.vertexPoint M v) q) :
    v = .inl (S.incidenceVariable M e) ∨ v = .inr (S.incidenceClause e) := by
  obtain ⟨f,hf⟩ := S.vertex_has_incidence M a ha v
  by_cases hef : e = f
  · simpa only [hef] using hf
  have hp : Trace (S.incidencePath M f) (S.vertexPoint M v) := by
    rcases hf with rfl|rfl
    · exact (S.incidence_endpoint_trace M f).1
    · exact (S.incidence_endpoint_trace M f).2
  have htf := S.trace_window_in_tube M (by omega) f _ q hp hv
  obtain ⟨p,hp,hnear⟩ := S.incidence_tube_meet hm hlevels hR hK e f hef q ht htf
  have heq := nearPoint_unique hR hK (S.vertexPoint M v) p q hv hnear
  rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact Or.inl (S.vertexPoint_injective hm hlevels heq)
  · exact Or.inr (S.vertexPoint_injective hm hlevels heq)

theorem connector_avoids_other_nodes (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (v : Fin no ⊕ (Fin nc ⊕ Fin no))
    (hv : v ≠ .inl (S.incidenceVariable M e)) (hc : v ≠ .inr (S.incidenceClause e))
    (i : Fin 5) (q : Int × Int) :
    ¬(Trace ((S.connectorChain M a ha e).path i) q ∧ NearPoint 10000 21 (S.vertexPoint M v) q) := by
  rintro ⟨ht,hq⟩
  have h := S.incidenceTube_near_vertex hm hlevels (by decide : (0:Int) ≤ 21) (by decide)
    a ha e v q (S.connectorChain_corridor hm hlevels a ha e i q ht) hq
  exact h.elim hv hc

theorem incidence_segment_near_variable (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (e : Incidence no) (s : Segment) (hs : s ∈ segments (S.incidencePath M e))
    (q : Int × Int) (ht : Tube K R s.1 s.2 q)
    (hq : NearPoint K R (S.vertexPoint M (.inl (S.incidenceVariable M e))) q) :
    s = (S.vertexPoint M (.inl (S.incidenceVariable M e)),(S.incidencePath M e).getD 1 (0,0)) := by
  have he := (S.incidence_endpoints M e).1
  have h := CPGEndpointSegmentIsolation.tube_at_start hR hK (S.incidencePath M e)
    (S.incidence_checked hm hlevels e) s hs q ht (by simpa only [he,vertexPoint] using hq)
  simpa only [he,vertexPoint] using h

theorem incidence_segment_near_clause (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (e : Incidence no) (s : Segment) (hs : s ∈ segments (S.incidencePath M e))
    (q : Int × Int) (ht : Tube K R s.1 s.2 q)
    (hq : NearPoint K R (S.vertexPoint M (.inr (S.incidenceClause e))) q) :
    s = ((S.incidencePath M e).getD ((S.incidencePath M e).length-2) (0,0),
      S.vertexPoint M (.inr (S.incidenceClause e))) := by
  have he := (S.incidence_endpoints M e).2.1
  have h := CPGEndpointSegmentIsolation.tube_at_finish hR hK (S.incidencePath M e)
    (S.incidence_checked hm hlevels e) s hs q ht (by simpa only [he,vertexPoint] using hq)
  simpa only [he,vertexPoint] using h

#print axioms incidence_endpoint_trace
#print axioms vertex_has_incidence
#print axioms incidenceTube_near_vertex
#print axioms connector_avoids_other_nodes
#print axioms incidence_segment_near_variable
#print axioms incidence_segment_near_clause

end CPGBookOccurrenceLayout.Input
