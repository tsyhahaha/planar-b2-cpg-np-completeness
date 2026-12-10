import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
The four-cycle composition, separated from its geometric extraction.
`blocked` denotes an endpoint occupied inside a private base copy. Its exclusion
from other roots must be obtained from the forbidden cross-copy adjacencies.
The theorem proves that every other root endpoint is used by a cycle contact.
It is not, by itself, a formal theorem about the full 52-vertex CPG graph.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace CPGCycleEndpoint

abbrev Root := Fin 4
abbrev Point := Int × Int

def left (i : Root) : Root := i
def right (i : Root) : Root := ⟨(i.val+1)%4, Nat.mod_lt _ (by decide)⟩
def cycleAdj (u v : Root) : Bool := decide (u.val % 2 ≠ v.val % 2)

theorem edge_distinct : ∀ i : Root, left i ≠ right i := by decide

theorem union_has_nonedge : ∀ i j : Root, i ≠ j → ∃ u v : Root,
    u ≠ v ∧ cycleAdj u v = false ∧
    (u = left i ∨ u = right i ∨ u = left j ∨ u = right j) ∧
    (v = left i ∨ v = right i ∨ v = left j ∨ v = right j) := by decide

structure RootContacts where
  trace : Root → Set Point
  endpoint : Root → Bool → Point
  blocked : Root → Bool
  contact : Root → Point
  on_left : ∀ i, contact i ∈ trace (left i)
  on_right : ∀ i, contact i ∈ trace (right i)
  meeting_adj : ∀ u v p, u ≠ v → p ∈ trace u → p ∈ trace v → cycleAdj u v = true
  cover : ∀ i, (∃ b, contact i = endpoint (left i) b) ∨
    (∃ b, contact i = endpoint (right i) b)
  blocked_exclusion : ∀ r s, r ≠ s → endpoint r (blocked r) ∉ trace s

namespace RootContacts

variable (R : RootContacts)

theorem contacts_injective : Function.Injective R.contact := by
  intro i j hpoint
  by_contra hne
  obtain ⟨u,v,huv,hnon,hu,hv⟩ := union_has_nonedge i j hne
  have mem (w : Root)
      (hw : w = left i ∨ w = right i ∨ w = left j ∨ w = right j) :
      R.contact i ∈ R.trace w := by
    rcases hw with h|h|h|h
    · simpa [h] using R.on_left i
    · simpa [h] using R.on_right i
    · simpa [h,hpoint] using R.on_left j
    · simpa [h,hpoint] using R.on_right j
  have yes := R.meeting_adj u v (R.contact i) huv (mem u hu) (mem v hv)
  rw [hnon] at yes
  contradiction

theorem all_available_endpoints_used (r : Root) (b : Bool) (hb : b ≠ R.blocked r) :
    ∃ i, R.contact i = R.endpoint r b := by
  classical
  have chooseable (i : Root) : ∃ x : Root × Bool,
      (x.1 = left i ∨ x.1 = right i) ∧ R.contact i = R.endpoint x.1 x.2 := by
    rcases R.cover i with ⟨a,h⟩|⟨a,h⟩
    · exact ⟨(left i,a),Or.inl rfl,h⟩
    · exact ⟨(right i,a),Or.inr rfl,h⟩
  let selected (i : Root) := Classical.choose (chooseable i)
  have selected_spec (i : Root) := Classical.choose_spec (chooseable i)
  have free_bit (i : Root) : (selected i).2 ≠ R.blocked (selected i).1 := by
    intro he
    have hs : R.contact i = R.endpoint (selected i).1 (selected i).2 :=
      (selected_spec i).2
    rw [he] at hs
    rcases (selected_spec i).1 with hl|hr
    · have no := R.blocked_exclusion (left i) (right i) (edge_distinct i)
      have on := R.on_right i
      rw [hs,hl] at on
      exact no on
    · have no := R.blocked_exclusion (right i) (left i) (Ne.symm (edge_distinct i))
      have on := R.on_left i
      rw [hs,hr] at on
      exact no on
  have two_bits (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  have owner_injective : Function.Injective (fun i => (selected i).1) := by
    intro i j howner
    change (selected i).1 = (selected j).1 at howner
    have bit_eq : (selected i).2 = (selected j).2 := by
      apply two_bits _ _ (R.blocked (selected i).1) (free_bit i)
      simpa [howner] using free_bit j
    apply R.contacts_injective
    calc
      R.contact i = R.endpoint (selected i).1 (selected i).2 := (selected_spec i).2
      _ = R.endpoint (selected j).1 (selected j).2 := by rw [howner,bit_eq]
      _ = R.contact j := (selected_spec j).2.symm
  have onto := Finite.surjective_of_injective owner_injective
  obtain ⟨i,hi⟩ := onto r
  change (selected i).1 = r at hi
  have he : (selected i).2 = b := by
    apply two_bits _ _ (R.blocked r)
    · simpa [hi] using free_bit i
    · exact hb
  have final : R.contact i = R.endpoint (selected i).1 (selected i).2 :=
    (selected_spec i).2
  rw [hi,he] at final
  exact ⟨i,final⟩

def available (r : Root) : Point := R.endpoint r (!(R.blocked r))

theorem contact_bit_available (i r : Root) (b : Bool)
    (incident : r = left i ∨ r = right i) (hit : R.contact i = R.endpoint r b) :
    b = !(R.blocked r) := by
  have hne : b ≠ R.blocked r := by
    intro he
    rw [he] at hit
    rcases incident with hl|hr
    · subst r
      have no := R.blocked_exclusion (left i) (right i) (edge_distinct i)
      have on := R.on_right i
      rw [hit] at on
      exact no on
    · subst r
      have no := R.blocked_exclusion (right i) (left i) (Ne.symm (edge_distinct i))
      have on := R.on_left i
      rw [hit] at on
      exact no on
  cases b <;> cases hb : R.blocked r <;> simp_all

theorem contact_available (i : Root) : ∃ r, R.contact i = R.available r := by
  rcases R.cover i with ⟨b,hb⟩ | ⟨b,hb⟩
  · have bit := R.contact_bit_available i (left i) b (Or.inl rfl) hb
    exact ⟨left i,by simpa [available,bit] using hb⟩
  · have bit := R.contact_bit_available i (right i) b (Or.inr rfl) hb
    exact ⟨right i,by simpa [available,bit] using hb⟩

theorem available_injective : Function.Injective R.available := by
  classical
  let owner (i : Root) := Classical.choose (R.contact_available i)
  have owner_hit (i : Root) : R.contact i = R.available (owner i) :=
    Classical.choose_spec (R.contact_available i)
  have owner_inj : Function.Injective owner := by
    intro i j h
    apply R.contacts_injective
    rw [owner_hit i,owner_hit j,h]
  have onto := Finite.surjective_of_injective owner_inj
  intro r s h
  obtain ⟨i,hi⟩ := onto r
  obtain ⟨j,hj⟩ := onto s
  have contacts : R.contact i = R.contact j := by
    rw [owner_hit i,owner_hit j,hi,hj]
    exact h
  have ij := R.contacts_injective contacts
  exact hi.symm.trans ((congrArg owner ij).trans hj)

/-- Every selected C4 contact uses exactly one root endpoint. -/
theorem no_endpoint_endpoint_contact (i : Root)
    (hl : ∃ b, R.contact i = R.endpoint (left i) b) :
    ¬∃ b, R.contact i = R.endpoint (right i) b := by
  obtain ⟨a,ha⟩ := hl
  rintro ⟨b,hb⟩
  have a_free := R.contact_bit_available i (left i) a (Or.inl rfl) ha
  have b_free := R.contact_bit_available i (right i) b (Or.inr rfl) hb
  have same : R.available (left i) = R.available (right i) := by
    simpa [available,a_free,b_free] using ha.symm.trans hb
  exact edge_distinct i (R.available_injective same)

#print axioms contacts_injective
#print axioms all_available_endpoints_used
#print axioms available_injective
#print axioms no_endpoint_endpoint_contact

end RootContacts
end CPGCycleEndpoint
