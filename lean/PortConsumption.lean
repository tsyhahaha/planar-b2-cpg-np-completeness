import PolylineGeometry

/-! If both endpoints of each of two port paths are unavailable to a terminal,
the two adjacencies consume both terminal endpoints. This is geometric, with no
bend bound or assumed arithmetic charge. -/

set_option autoImplicit false

namespace CPGPortConsumption

open CPGPolyline

variable {n : Nat} (R : Representation n)

theorem forbidden_port_uses_terminal_endpoint (t u : Fin n)
    (edge : R.adj t u = true)
    (forbidden : ∀ b, (R.path u).endpoint b ∉ (R.path t).piece.trace) :
    ∃ b, R.contact t u = (R.path t).endpoint b := by
  have on := R.contact_mem edge
  rcases R.touch_only t u (R.edge_ne edge) _ on.1 on.2 with h|⟨b,hb⟩
  · exact h
  · exact False.elim (forbidden b (by simpa [hb] using on.1))

theorem two_ports_exhaust_endpoints (t u v : Fin n) (different : u ≠ v)
    (left : R.adj t u = true) (right : R.adj t v = true)
    (left_forbidden : ∀ b, (R.path u).endpoint b ∉ (R.path t).piece.trace)
    (right_forbidden : ∀ b, (R.path v).endpoint b ∉ (R.path t).piece.trace) :
    ∀ b, (R.path t).endpoint b ∈ (R.path u).piece.trace ∨
      (R.path t).endpoint b ∈ (R.path v).piece.trace := by
  obtain ⟨a,ha⟩ := forbidden_port_uses_terminal_endpoint R t u left left_forbidden
  obtain ⟨b,hb⟩ := forbidden_port_uses_terminal_endpoint R t v right right_forbidden
  have distinct_contacts : R.contact t u ≠ R.contact t v := by
    intro he
    have hu := (R.contact_mem left).2
    have hv := (R.contact_mem right).2
    rw [← he] at hv
    rcases R.touch_only u v different _ hu hv with ⟨c,hc⟩|⟨c,hc⟩
    · exact left_forbidden c (by simpa [hc] using (R.contact_mem left).1)
    · exact right_forbidden c (by simpa [hc] using (R.contact_mem left).1)
  have ab : a ≠ b := by
    intro he
    apply distinct_contacts
    rw [ha,hb,he]
  have hu : (R.path t).endpoint a ∈ (R.path u).piece.trace := by
    simpa [ha] using (R.contact_mem left).2
  have hv : (R.path t).endpoint b ∈ (R.path v).piece.trace := by
    simpa [hb] using (R.contact_mem right).2
  intro c
  have choice : c = a ∨ c = b := by cases a <;> cases b <;> cases c <;> simp_all
  rcases choice with h|h
  · exact Or.inl (by simpa [h] using hu)
  · exact Or.inr (by simpa [h] using hv)

theorem exhausted_endpoint_unavailable (t u v w : Fin n) (different : u ≠ v)
    (left : R.adj t u = true) (right : R.adj t v = true)
    (left_forbidden : ∀ b, (R.path u).endpoint b ∉ (R.path t).piece.trace)
    (right_forbidden : ∀ b, (R.path v).endpoint b ∉ (R.path t).piece.trace)
    (wu : w ≠ u) (wv : w ≠ v)
    (no_left : R.adj u w = false) (no_right : R.adj v w = false) :
    ∀ b, (R.path t).endpoint b ∉ (R.path w).piece.trace := by
  intro b hw
  rcases two_ports_exhaust_endpoints R t u v different left right left_forbidden right_forbidden b
    with hu|hv
  · have yes := (R.adjacency u w (Ne.symm wu)).mpr ⟨_,hu,hw⟩
    rw [no_left] at yes
    contradiction
  · have yes := (R.adjacency v w (Ne.symm wv)).mpr ⟨_,hv,hw⟩
    rw [no_right] at yes
    contradiction

theorem occupied_endpoint_forbidden (u z t : Fin n) (b : Bool)
    (occupied : (R.path u).endpoint b ∈ (R.path z).piece.trace)
    (different : z ≠ t) (nonedge : R.adj z t = false) :
    (R.path u).endpoint b ∉ (R.path t).piece.trace := by
  intro hon
  have yes := (R.adjacency z t different).mpr ⟨_,occupied,hon⟩
  rw [nonedge] at yes
  contradiction

#print axioms two_ports_exhaust_endpoints
#print axioms exhausted_endpoint_unavailable

end CPGPortConsumption
