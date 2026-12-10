import CoordinateCertificate
import Mathlib.Data.Fintype.Fin

/-! Four explicit coordinate certificates for positive F52 attachment. The
rotation is evaluated on fixed finite data; no rotation-invariance axiom or
general geometric theorem is assumed here. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGOrientedGadget

open CPGCoordinateCertificate

/-- Indices 0,1,2,3 mean attachment down, right, up, left respectively. -/
def rotate (d : Fin 4) (p : Point) : Point :=
  match d.val with
  | 0 => p
  | 1 => (-p.2,p.1)
  | 2 => (-p.1,-p.2)
  | _ => (p.2,-p.1)

def tip (d : Fin 4) : Point := rotate d (0,-2000)

def paths (d : Fin 4) : List Path :=
  gadgetPaths.map (fun p => p.map (fun z => rotate d (z.1-106,z.2-2000)))

def strictSide (d : Fin 4) (p : Point) : Prop :=
  match d.val with
  | 0 => p.2 < 0
  | 1 => 0 < p.1
  | 2 => 0 < p.2
  | _ => p.1 < 0

instance (d : Fin 4) (p : Point) : Decidable (strictSide d p) := by
  unfold strictSide
  split <;> infer_instance

def bounds (d : Fin 4) (p : Point) : Prop :=
  -3000 ≤ p.1 ∧ p.1 ≤ 3000 ∧ -3000 ≤ p.2 ∧ p.2 ≤ 3000 ∧ strictSide d p

instance (d : Fin 4) (p : Point) : Decidable (bounds d p) := by
  unfold bounds
  infer_instance

theorem paths_length (d : Fin 4) : (paths d).length = 52 := by simp [paths,gadgetPaths]

theorem coordinates_valid : ∀ d : Fin 4, drawingCheck (paths d) gadgetEdges = true := by decide

theorem coordinate_bounds : ∀ d : Fin 4, ∀ w : Fin 52,
    ∀ s ∈ segments ((paths d).getD w.val []), bounds d s.1 ∧ bounds d s.2 := by decide

theorem stub_intersections : ∀ d : Fin 4, ∀ w : Fin 52,
    ∀ s ∈ segments ((paths d).getD w.val []),
      intersection ((0,0),tip d) s = .none ∨
        (w = 0 ∧ intersection ((0,0),tip d) s = .point (tip d)) := by decide

theorem root_touch : ∀ d : Fin 4,
    (segments ((paths d).getD 0 [])).any (onSegment (tip d)) = true := by decide

#print axioms coordinates_valid
#print axioms coordinate_bounds
#print axioms stub_intersections
#print axioms root_touch

end CPGOrientedGadget
