import VariableCyclePaths
import IntegerRouteClearance

/-! Exact geometric contract for the five internal B1 connector paths.
The two terminal paths belong to their local templates and are not included
in this contract. All pair statements quantify over every grid point. -/

set_option autoImplicit false

namespace CPGConnectorChain
open CPGCoordinateCertificate CPGVariableCyclePaths CPGIntegerRouteClearance

structure Data where
  node : Fin 6 → Int × Int
  tail : Fin 5 → Int × Int

namespace Data

def path (C : Data) (i : Fin 5) : Path := [C.node ⟨i.val+1,by omega⟩,C.node i.castSucc,C.tail i]

structure Valid (C : Data) : Prop where
  checked : ∀ i, pathCheck (C.path i) = true
  contact : ∀ i j, i.val < j.val → ∀ q,
    (Trace (C.path i) q ∧ Trace (C.path j) q) ↔
      (j.val = i.val+1 ∧ q = C.node j.castSucc)
  free : ∀ i j, i ≠ j → ¬Trace (C.path j) (C.tail i)
  unit : ∀ i, NearPoint 1 1 (C.node i.castSucc) (C.tail i)

theorem short (C : Data) (i : Fin 5) : (C.path i).length = 3 := rfl

theorem tail_near_trace (C : Data) (h : C.Valid) (i : Fin 5) (q : Int × Int)
    (hq : CPGSegmentDirections.onBox (C.node i.castSucc) (C.tail i) q) :
    NearPoint 1 1 (C.node i.castSucc) q := by
  have hu := h.unit i
  simp only [NearPoint,Int.one_mul] at hu ⊢
  simp only [CPGSegmentDirections.onBox] at hq
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

#print axioms tail_near_trace

end Data
end CPGConnectorChain
