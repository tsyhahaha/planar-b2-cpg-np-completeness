import PortConsumption

/-! Short consequences used by clause ports and false terminators. -/

set_option autoImplicit false

namespace CPGPortConsumption

open CPGPolyline

theorem free_and_occupied_forbid_both {n : Nat} (R : Representation n)
    (u center terminal : Fin n) (freeBit usedBit : Bool)
    (different_bits : usedBit ≠ freeBit)
    (free : (R.path u).endpoint freeBit ∉ (R.path terminal).piece.trace)
    (occupied : (R.path u).endpoint usedBit ∈ (R.path center).piece.trace)
    (different : center ≠ terminal) (nonedge : R.adj center terminal = false) :
    ∀ b, (R.path u).endpoint b ∉ (R.path terminal).piece.trace := by
  intro b
  by_cases h : b = freeBit
  · simpa [h] using free
  · have two_bits : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    have same := two_bits b usedBit freeBit h different_bits
    rw [same]
    exact occupied_endpoint_forbidden R u center terminal usedBit occupied different nonedge

theorem free_terminal_cannot_meet_zero_port {n : Nat} (R : Representation n)
    (t u v : Fin n) (different : u ≠ v)
    (left : R.adj t u = true) (right : R.adj t v = true)
    (left_forbidden : ∀ b, (R.path u).endpoint b ∉ (R.path t).piece.trace)
    (right_forbidden : ∀ b, (R.path v).endpoint b ∉ (R.path t).piece.trace)
    (b : Bool) (free_left : (R.path t).endpoint b ∉ (R.path u).piece.trace)
    (free_right : (R.path t).endpoint b ∉ (R.path v).piece.trace) : False := by
  rcases two_ports_exhaust_endpoints R t u v different left right left_forbidden right_forbidden b
    with hl|hr
  · exact free_left hl
  · exact free_right hr

#print axioms free_and_occupied_forbid_both
#print axioms free_terminal_cannot_meet_zero_port

end CPGPortConsumption
