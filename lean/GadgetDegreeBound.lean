import GadgetRootForcing
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace CPGGadget

theorem degree_le_nine : ∀ a : Fin 52,
    (Finset.univ.filter (fun b => adj a b = true)).card ≤ 9 := by decide

#print axioms degree_le_nine

end CPGGadget
