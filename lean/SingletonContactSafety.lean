import ConnectorWindowTransport

/-! Convert a unique-contact theorem and endpoint ownership into the actual
Boolean pair-safety check, explicitly excluding positive-length overlaps. -/

set_option autoImplicit false

namespace CPGCoordinateCertificate
open CPGSegmentDirections CPGVariableCyclePaths

theorem checked_contact_iff (p r : Path) (hp : pathCheck p = true) (hr : pathCheck r = true) :
    contact p r = true ↔ ∃ q, Trace p q ∧ Trace r q := by
  simp only [contact,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨s,hs,t,ht,hnone⟩
    have sax := pathCheck_axial hp s hs
    have tax := pathCheck_axial hr t ht
    cases hi : intersection s t with
    | none => exact False.elim (hnone hi)
    | point q =>
        have hq := (intersection_point_iff s t sax tax q hi q).mpr rfl
        exact ⟨q,⟨s,hs,hq.1⟩,⟨t,ht,hq.2⟩⟩
    | overlap =>
        obtain ⟨q,d,hd,he⟩ := overlap_common_direction s t sax tax hi
        exact ⟨q,⟨s,hs,(Finset.mem_filter.mp hd).2.1⟩,⟨t,ht,(Finset.mem_filter.mp he).2.1⟩⟩
  · rintro ⟨q,⟨s,hs,hq⟩,⟨t,ht,hq'⟩⟩
    refine ⟨s,hs,t,ht,?_⟩
    exact fun hn => intersection_none s t (pathCheck_axial hp s hs) (pathCheck_axial hr t ht) hn q ⟨hq,hq'⟩

theorem pairSafe_of_singleton (p r : Path) (hp : pathCheck p = true) (hr : pathCheck r = true)
    (tip : Int × Int) (single : ∀ q, Trace p q → Trace r q → q = tip)
    (touch : ∀ q, Trace p q → Trace r q → q ∈ ends p ∨ q ∈ ends r) : pairSafe p r = true := by
  simp only [pairSafe,List.all_eq_true]
  intro s hs t ht
  have sax := pathCheck_axial hp s hs
  have tax := pathCheck_axial hr t ht
  cases hi : intersection s t with
  | none => rfl
  | point q =>
      have hq := (intersection_point_iff s t sax tax q hi q).mpr rfl
      change (ends p ++ ends r).contains q = true
      exact List.contains_iff_mem.mpr (List.mem_append.mpr (touch q ⟨s,hs,hq.1⟩ ⟨t,ht,hq.2⟩))
  | overlap =>
      obtain ⟨q,d,hd,he⟩ := overlap_common_direction s t sax tax hi
      have hq := (Finset.mem_filter.mp hd).2.1
      have hq' := (Finset.mem_filter.mp he).2.1
      have htq := single q ⟨s,hs,hq⟩ ⟨t,ht,hq'⟩
      have hpoint := intersection_of_single s t sax tax tip
        (by simpa only [htq] using And.intro hq hq')
        (fun q hq hq' => single q ⟨s,hs,hq⟩ ⟨t,ht,hq'⟩)
      rw [hi] at hpoint
      contradiction

#print axioms checked_contact_iff
#print axioms pairSafe_of_singleton

end CPGCoordinateCertificate

namespace CPGConnectorChain.Frame
open CPGCoordinateCertificate CPGRouteSubdivision

theorem short_checked_map (F : CPGConnectorChain.Frame) (p : Path) (hp : pathCheck p = true)
    (hshort : p.length ≤ 3) : pathCheck (F.path p) = true := by
  have hlo : 2 ≤ p.length := by
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact hp.1.1.1
  rcases short_list_cases p hlo (by omega) with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  · exact (pathCheck_two _ _).mpr (F.axial_map a b ((pathCheck_two a b).mp hp))
  · exact F.three_checked_map a b c hp
  · simp at hshort

#print axioms short_checked_map

end CPGConnectorChain.Frame
