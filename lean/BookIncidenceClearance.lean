import BookIncidenceVertices
import IntegerRouteClearance

/-! Quantitative clearance for the actual unified incidence routes and
their node windows. This bounds where any future bounded perturbations could
meet; correctness of the perturbed connectors themselves remains separate. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGSegmentDirections CPGIntegerRouteClearance

variable {nv nc no : Nat}

def incidenceTube (S : Input nv nc no) (M K R : Int) (e : Incidence no) (q : Int × Int) : Prop :=
  ∃ s ∈ segments (S.incidencePath M e), Tube K R s.1 s.2 q

theorem incidence_tube_meet (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (e f : Incidence no) (hne : e ≠ f) (q : Int × Int)
    (he : S.incidenceTube M K R e q) (hf : S.incidenceTube M K R f q) :
    ∃ p, S.IncidenceMeeting M e f p ∧ NearPoint K R p q := by
  obtain ⟨s,hs,hse⟩ := he
  obtain ⟨t,ht,htf⟩ := hf
  have sax := pathCheck_axial (S.incidence_checked hm hlevels e) s hs
  have tax := pathCheck_axial (S.incidence_checked hm hlevels f) t ht
  cases hi : intersection s t with
  | none =>
      exact False.elim (tubes_disjoint hR hK s.1 s.2 t.1 t.2
        (intersection_none s t sax tax hi) q ⟨hse,htf⟩)
  | overlap => exact False.elim (S.incidence_no_overlap hm hlevels e f hne s hs t ht hi)
  | point p =>
      have hp := (intersection_point_iff s t sax tax p hi p).mpr rfl
      refine ⟨p,S.incidence_pair hm hlevels e f hne p ⟨s,hs,hp.1⟩ ⟨t,ht,hp.2⟩,?_⟩
      exact tubes_localized hR hK s.1 s.2 t.1 t.2 p q
        (fun z hz1 hz2 => (intersection_point_iff s t sax tax p hi z).mp ⟨hz1,hz2⟩) hse htf

theorem nonincident_tubes_disjoint (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (e f : Incidence no) (hv : S.incidenceVariable M e ≠ S.incidenceVariable M f)
    (hc : S.incidenceClause e ≠ S.incidenceClause f) :
    ∀ q, ¬(S.incidenceTube M K R e q ∧ S.incidenceTube M K R f q) := by
  rintro q ⟨he,hf⟩
  have hne : e ≠ f := fun h => hv (congrArg (S.incidenceVariable M) h)
  obtain ⟨p,hp,_⟩ := S.incidence_tube_meet hm hlevels hR hK e f hne q he hf
  exact hp.elim (fun h => hv h.1) (fun h => hc h.1)

theorem vertex_windows_disjoint (S : Input nv nc no) {M K R : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (hR : 0 ≤ R) (hK : 2*R < K)
    (a b : Fin no ⊕ (Fin nc ⊕ Fin no)) (hne : a ≠ b) :
    ∀ q, ¬(NearPoint K R (S.vertexPoint M a) q ∧ NearPoint K R (S.vertexPoint M b) q) := by
  rintro q ⟨ha,hb⟩
  have hx := interval_overlap hR hK (le_refl (S.vertexPoint M a).1)
    (le_refl (S.vertexPoint M b).1) ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
  have hy := interval_overlap hR hK (le_refl (S.vertexPoint M a).2)
    (le_refl (S.vertexPoint M b).2) ha.2.2 hb.2.2
  have he : S.vertexPoint M a = S.vertexPoint M b := Prod.ext (by omega) (by omega)
  exact hne (S.vertexPoint_injective hm hlevels he)

#print axioms incidence_tube_meet
#print axioms nonincident_tubes_disjoint
#print axioms vertex_windows_disjoint

end CPGBookOccurrenceLayout.Input
