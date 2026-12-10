import CycleInterior

/-! Every geometric meeting on a C4 edge equals its selected contact, provided
the meeting uses an endpoint. This rules out an unnoticed second contact. -/

set_option autoImplicit false

namespace CPGCycleEndpoint.RootContacts

variable (R : RootContacts)

theorem point_on_edges_unique (i j : Root) (p : Point)
    (hil : p ∈ R.trace (left i)) (hir : p ∈ R.trace (right i))
    (hjl : p ∈ R.trace (left j)) (hjr : p ∈ R.trace (right j)) : i = j := by
  by_contra ne
  obtain ⟨u,v,huv,nonedge,hu,hv⟩ := union_has_nonedge i j ne
  have on (w : Root) (hw : w = left i ∨ w = right i ∨ w = left j ∨ w = right j) :
      p ∈ R.trace w := by
    rcases hw with h|h|h|h
    · simpa [h] using hil
    · simpa [h] using hir
    · simpa [h] using hjl
    · simpa [h] using hjr
  have yes := R.meeting_adj u v p huv (on u hu) (on v hv)
  rw [nonedge] at yes
  contradiction

theorem point_on_edge_is_selected (i : Root) (p : Point)
    (hl : p ∈ R.trace (left i)) (hr : p ∈ R.trace (right i))
    (cover : (∃ b, p = R.endpoint (left i) b) ∨ (∃ b, p = R.endpoint (right i) b)) :
    p = R.contact i := by
  have choose_contact : ∃ j, R.contact j = p := by
    rcases cover with ⟨b,hb⟩|⟨b,hb⟩
    · have free : b ≠ R.blocked (left i) := by
        intro h
        rw [h] at hb
        rw [hb] at hr
        exact R.blocked_exclusion (left i) (right i) (edge_distinct i) hr
      obtain ⟨j,hj⟩ := R.all_available_endpoints_used (left i) b free
      exact ⟨j,hj.trans hb.symm⟩
    · have free : b ≠ R.blocked (right i) := by
        intro h
        rw [h] at hb
        rw [hb] at hl
        exact R.blocked_exclusion (right i) (left i) (Ne.symm (edge_distinct i)) hl
      obtain ⟨j,hj⟩ := R.all_available_endpoints_used (right i) b free
      exact ⟨j,hj.trans hb.symm⟩
  obtain ⟨j,hj⟩ := choose_contact
  have jl := R.on_left j
  have jr := R.on_right j
  rw [hj] at jl jr
  have ij := R.point_on_edges_unique i j p hl hr jl jr
  simpa [ij] using hj.symm

#print axioms point_on_edge_is_selected

end CPGCycleEndpoint.RootContacts
