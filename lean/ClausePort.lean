import PolylineGeometry

/-! A clause center has only two endpoints, so one of three pairwise separated
ports avoids both of them. Its two paths must use their available endpoints on
the center's interior. The third port of a two-literal clause is handled later
by a false terminator and the generic endpoint-consumption lemma. -/

set_option autoImplicit false

namespace CPGClausePort

open CPGPolyline

theorem exists_port_avoiding_center_ends {n : Nat} (R : Representation n)
    (f : Fin 3 × Bool → Fin n) (inj : Function.Injective f) (center : Fin n)
    (separate : ∀ i j : Fin 3, i ≠ j → ∀ a b,
      R.adj (f (i,a)) (f (j,b)) = false) :
    ∃ i : Fin 3, ∀ a b, (R.path center).endpoint b ∉ (R.path (f (i,a))).piece.trace := by
  classical
  by_contra none
  have choices (i : Fin 3) : ∃ x : Bool × Bool,
      (R.path center).endpoint x.1 ∈ (R.path (f (i,x.2))).piece.trace := by
    by_contra h
    apply none
    refine ⟨i,?_⟩
    intro a b hon
    exact h ⟨(b,a),hon⟩
  let selected (i : Fin 3) := Classical.choose (choices i)
  have on (i : Fin 3) : (R.path center).endpoint (selected i).1 ∈
      (R.path (f (i,(selected i).2))).piece.trace := Classical.choose_spec (choices i)
  have bits_injective : Function.Injective (fun i => (selected i).1) := by
    intro i j same
    by_contra ne
    have distinct : f (i,(selected i).2) ≠ f (j,(selected j).2) := by
      intro e
      exact ne (congrArg Prod.fst (inj e))
    have hj := on j
    change (selected i).1 = (selected j).1 at same
    rw [← same] at hj
    have yes := (R.adjacency _ _ distinct).mpr ⟨_,on i,hj⟩
    rw [separate i j ne] at yes
    contradiction
  have card := Fintype.card_le_of_injective _ bits_injective
  simp at card

theorem exists_zero_port {n : Nat} (R : Representation n)
    (f : Fin 3 × Bool → Fin n) (inj : Function.Injective f) (center : Fin n)
    (outside : ∀ x, center ≠ f x)
    (separate : ∀ i j : Fin 3, i ≠ j → ∀ a b,
      R.adj (f (i,a)) (f (j,b)) = false)
    (spokes : ∀ x, R.adj center (f x) = true)
    (blocked : Fin 3 × Bool → Bool)
    (free : ∀ x w, w ≠ f x →
      (R.path (f x)).endpoint (blocked x) ∉ (R.path w).piece.trace) :
    ∃ i : Fin 3, ∀ a, ∃ b, b ≠ blocked (i,a) ∧
      (R.path (f (i,a))).endpoint b ∈ (R.path center).piece.trace ∧
      (∀ c, (R.path (f (i,a))).endpoint b ≠ (R.path center).endpoint c) := by
  obtain ⟨i,avoid⟩ := exists_port_avoiding_center_ends R f inj center separate
  refine ⟨i,?_⟩
  intro a
  have on := R.contact_mem (spokes (i,a))
  have cover := R.touch_only center (f (i,a)) (outside (i,a)) _ on.1 on.2
  rcases cover with ⟨c,hc⟩|⟨b,hb⟩
  · exact False.elim (avoid a c (by simpa [hc] using on.2))
  · have member : (R.path (f (i,a))).endpoint b ∈ (R.path center).piece.trace := by
      simpa [hb] using on.1
    refine ⟨b,?_,member,?_⟩
    · intro same
      rw [same] at member
      exact free (i,a) center (outside (i,a)) member
    · intro c same
      have port := (R.path (f (i,a))).endpoint_mem b
      rw [same] at port
      exact avoid a c port

#print axioms exists_port_avoiding_center_ends
#print axioms exists_zero_port

end CPGClausePort
