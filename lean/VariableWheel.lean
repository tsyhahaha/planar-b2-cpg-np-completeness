import PolylineGeometry
import CycleInterior

/-! Geometric soundness of the variable wheel: a free endpoint on every rim
path forces the center to realize one of the two opposite port matchings. -/

set_option autoImplicit false

namespace CPGVariableWheel

open CPGPolyline CPGCycleEndpoint

variable {n : Nat} (R : Representation n)
variable (f : Root → Fin n) (inj : Function.Injective f)
variable (shape : ∀ r s, R.adj (f r) (f s) = cycleAdj r s)
variable (blocked : Root → Bool)
variable (free : ∀ r w, w ≠ f r → (R.path (f r)).endpoint (blocked r) ∉ (R.path w).piece.trace)

noncomputable def cycleModel : RootContacts where
  trace := fun r => (R.path (f r)).piece.trace
  endpoint := fun r => (R.path (f r)).endpoint
  blocked := blocked
  contact := fun i => R.contact (f (left i)) (f (right i))
  on_left := by
    intro i
    apply (R.contact_mem _).1
    rw [shape]
    have h : ∀ i : Root, cycleAdj (left i) (right i) = true := by decide
    exact h i
  on_right := by
    intro i
    apply (R.contact_mem _).2
    rw [shape]
    have h : ∀ i : Root, cycleAdj (left i) (right i) = true := by decide
    exact h i
  meeting_adj := by
    intro r s p hne hr hs
    rw [← shape]
    exact (R.adjacency (f r) (f s) (fun h => hne (inj h))).mpr ⟨p,hr,hs⟩
  cover := by
    intro i
    have h : R.adj (f (left i)) (f (right i)) = true := by
      rw [shape]
      have hc : ∀ i : Root, cycleAdj (left i) (right i) = true := by decide
      exact hc i
    exact R.touch_only _ _ (R.edge_ne h) _ (R.contact_mem h).1 (R.contact_mem h).2
  blocked_exclusion := by
    intro r s hne
    exact free r (f s) (fun he => hne (inj he).symm)

include inj shape blocked free in
theorem contact_uses_center_endpoint (v : Fin n) (outside : ∀ r, v ≠ f r)
    (r : Root) (p : Int × Int) (hv : p ∈ (R.path v).piece.trace)
    (hr : p ∈ (R.path (f r)).piece.trace) : ∃ b, p = (R.path v).endpoint b := by
  let C := cycleModel R f inj shape blocked free
  rcases R.touch_only v (f r) (outside r) p hv hr with h|⟨b,hb⟩
  · exact h
  · have avail : b ≠ blocked r := by
      intro he
      rw [he] at hb
      have no := free r v (outside r)
      rw [hb] at hv
      exact no hv
    obtain ⟨s,_,hon,hinterior⟩ := C.available_endpoint_meets_interior r b avail
    change (R.path (f r)).endpoint b ∈ (R.path (f s)).piece.trace at hon
    change ¬∃ c, (R.path (f r)).endpoint b = (R.path (f s)).endpoint c at hinterior
    rw [← hb] at hon hinterior
    rcases R.touch_only v (f s) (outside s) p hv hon with h|h
    · exact h
    · exact False.elim (hinterior h)

theorem binary_matchings : ∀ a b c d : Bool, a ≠ c → b ≠ d →
    (a = b ∧ c = d ∧ a ≠ c) ∨ (a = d ∧ b = c ∧ a ≠ b) := by decide

include inj shape blocked free in
theorem center_realizes_matching (v : Fin n) (outside : ∀ r, v ≠ f r)
    (spokes : ∀ r, R.adj v (f r) = true) :
    ∃ side : Root → Bool,
      (∀ r, (R.path v).endpoint (side r) ∈ (R.path (f r)).piece.trace) ∧
      ((side 0 = side 1 ∧ side 2 = side 3 ∧ side 0 ≠ side 2) ∨
       (side 0 = side 3 ∧ side 1 = side 2 ∧ side 0 ≠ side 1)) := by
  classical
  have choices (r : Root) : ∃ b, (R.path v).endpoint b ∈ (R.path (f r)).piece.trace := by
    have on := R.contact_mem (spokes r)
    obtain ⟨b,hb⟩ := contact_uses_center_endpoint R f inj shape blocked free v outside
      r (R.contact v (f r)) on.1 on.2
    exact ⟨b,by simpa [hb] using on.2⟩
  let side (r : Root) := Classical.choose (choices r)
  have on (r : Root) : (R.path v).endpoint (side r) ∈ (R.path (f r)).piece.trace :=
    Classical.choose_spec (choices r)
  have different (r s : Root) (hne : r ≠ s) (nonedge : cycleAdj r s = false) :
      side r ≠ side s := by
    intro he
    have hs := on s
    rw [← he] at hs
    have yes := (R.adjacency (f r) (f s) (fun e => hne (inj e))).mpr ⟨_,on r,hs⟩
    rw [shape,nonedge] at yes
    contradiction
  refine ⟨side,on,?_⟩
  exact binary_matchings _ _ _ _
    (different 0 2 (by decide) (by decide)) (different 1 3 (by decide) (by decide))

#print axioms contact_uses_center_endpoint
#print axioms center_realizes_matching

end CPGVariableWheel
