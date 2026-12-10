import VariableWheel
import CycleIntersection
import PortConsumption

/-! A variable port occupied by a center endpoint forbids both endpoints of
both port paths to its terminal. This connects wheel matching to consumption. -/

set_option autoImplicit false

namespace CPGVariableWheel

open CPGPolyline CPGCycleEndpoint

theorem zero_port_endpoints_forbidden {n : Nat} (R : Representation n)
    (f : Root → Fin n) (inj : Function.Injective f)
    (shape : ∀ r s, R.adj (f r) (f s) = cycleAdj r s)
    (blocked : Root → Bool)
    (free : ∀ r w, w ≠ f r → (R.path (f r)).endpoint (blocked r) ∉ (R.path w).piece.trace)
    (i : Root) (center terminal : Fin n) (center_ne : center ≠ terminal)
    (outside : ∀ r, terminal ≠ f r)
    (no_center : R.adj center terminal = false)
    (no_others : ∀ r, r ≠ left i → r ≠ right i → R.adj (f r) terminal = false)
    (b : Bool)
    (on_left : (R.path center).endpoint b ∈ (R.path (f (left i))).piece.trace)
    (on_right : (R.path center).endpoint b ∈ (R.path (f (right i))).piece.trace) :
    ∀ r, (r = left i ∨ r = right i) → ∀ c,
      (R.path (f r)).endpoint c ∉ (R.path terminal).piece.trace := by
  let C := cycleModel R f inj shape blocked free
  let p := (R.path center).endpoint b
  have neq : f (left i) ≠ f (right i) := fun e => edge_distinct i (inj e)
  have selected : p = C.contact i := by
    apply C.point_on_edge_is_selected i p on_left on_right
    exact R.touch_only _ _ neq p on_left on_right
  intro r incident c ht
  by_cases hc : c = blocked r
  · rw [hc] at ht
    exact free r terminal (outside r) ht
  · obtain ⟨s,hs,hon,_⟩ := C.available_endpoint_meets_interior r c hc
    change (R.path (f r)).endpoint c ∈ (R.path (f s)).piece.trace at hon
    by_cases sl : s = left i
    · have rr : r = right i := by
        rcases incident with h|h
        · exact False.elim (hs (sl.trans h.symm))
        · exact h
      have self := (R.path (f r)).endpoint_mem c
      have left_mem : (R.path (f r)).endpoint c ∈ C.trace (left i) := by simpa [C,cycleModel,sl] using hon
      have right_mem : (R.path (f r)).endpoint c ∈ C.trace (right i) := by simpa [C,cycleModel,rr] using self
      have same := C.point_on_edge_is_selected i ((R.path (f r)).endpoint c) left_mem right_mem
        (R.touch_only _ _ neq _ left_mem right_mem)
      have point : (R.path (f r)).endpoint c = p := same.trans selected.symm
      have center_mem := (R.path center).endpoint_mem b
      have yes := (R.adjacency center terminal center_ne).mpr
        ⟨p,center_mem,by simpa [point] using ht⟩
      rw [no_center] at yes
      contradiction
    · by_cases sr : s = right i
      · have rl : r = left i := by
          rcases incident with h|h
          · exact h
          · exact False.elim (hs (sr.trans h.symm))
        have self := (R.path (f r)).endpoint_mem c
        have left_mem : (R.path (f r)).endpoint c ∈ C.trace (left i) := by simpa [C,cycleModel,rl] using self
        have right_mem : (R.path (f r)).endpoint c ∈ C.trace (right i) := by simpa [C,cycleModel,sr] using hon
        have same := C.point_on_edge_is_selected i ((R.path (f r)).endpoint c) left_mem right_mem
          (R.touch_only _ _ neq _ left_mem right_mem)
        have point : (R.path (f r)).endpoint c = p := same.trans selected.symm
        have center_mem := (R.path center).endpoint_mem b
        have yes := (R.adjacency center terminal center_ne).mpr
          ⟨p,center_mem,by simpa [point] using ht⟩
        rw [no_center] at yes
        contradiction
      · have yes := (R.adjacency (f s) terminal (Ne.symm (outside s))).mpr ⟨_,hon,ht⟩
        rw [no_others s sl sr] at yes
        contradiction

#print axioms zero_port_endpoints_forbidden

end CPGVariableWheel
