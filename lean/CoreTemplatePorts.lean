import CoreTemplateCoverage
import CoreTemplateRelabel

/-! Generated geometric interfaces for the finite port-selection tables. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace CPGCoreTemplatePorts
open CPGCoordinateCertificate CPGCorePortGeometry
open CPGCoreTemplateCoverage CPGCoreTemplateSymmetry CPGCoreTemplateRelabel

def points (i : Fin 6) : List Point :=
  match i.val with
  | 0 => [(-6, 1), (20, 4), (6, -1)]
  | 1 => [(-6, 1), (20, 4), (6, -1)]
  | 2 => [(-6, 1), (20, 4), (-20, -4)]
  | 3 => [(-6, 1), (20, 4), (-9, -20)]
  | 4 => [(11, -1), (-20, 4), (20, 8)]
  | _ => [(11, -1), (2, 20), (20, 8)]
def boundaries (i : Fin 6) : List Point :=
  match i.val with
  | 0 => [(-6, 20), (20, 4), (6, -20)]
  | 1 => [(-20, 1), (20, 4), (6, -20)]
  | 2 => [(-6, 20), (20, 4), (-20, -4)]
  | 3 => [(-6, 20), (20, 4), (-9, -20)]
  | 4 => [(11, -20), (-20, 4), (20, 8)]
  | _ => [(11, -20), (2, 20), (20, 8)]
def values (i : Fin 6) : List Bool :=
  match i.val with
  | 0 => [false, true, false]
  | 1 => [false, true, false]
  | 2 => [false, true, true]
  | 3 => [false, true, true]
  | 4 => [false, true, true]
  | _ => [false, true, true]


def term (i : Fin 6) (j : Fin 3) : Nat := (if i.val < 4 then 5 else 7)+j.val
def value (i : Fin 6) (j : Fin 3) : Bool := (values i).getD j.val false
def tip (i : Fin 6) (j : Fin 3) (s : Fin 8) : Point := point s ((points i).getD j.val (0,0))
def boundary (i : Fin 6) (j : Fin 3) (s : Fin 8) : Point := point s ((boundaries i).getD j.val (0,0))
def tail (d : Fin 4) (p : Point) (side : Bool) : Point :=
  if d.val%2 = 0 then (p.1+(if side then 1 else -1),p.2)
  else (p.1,p.2+(if side then 1 else -1))
def outward (d : Fin 4) (a b : Point) : Prop :=
  match d.val with
  | 0 => a.1 = b.1 ∧ b.2 < a.2
  | 1 => a.2 = b.2 ∧ a.1 < b.1
  | 2 => a.1 = b.1 ∧ a.2 < b.2
  | _ => a.2 = b.2 ∧ b.1 < a.1

instance (d : Fin 4) (p : Point) : Decidable (Side d p) := by
  unfold Side
  split <;> infer_instance

instance (d : Fin 4) (a b : Point) : Decidable (outward d a b) := by
  unfold outward
  split <;> infer_instance

theorem term_lt : ∀ i : Fin 6, ∀ j : Fin 3, term i j < (CPGLocalCoreTemplates.paths i).length := by decide

theorem variable_value : ∀ i : Fin 4, ∀ j : Fin 3,
    value ⟨i.val,by omega⟩ j = decide ((slot i j).val%2 = 1) := by decide

theorem clause_value : ∀ i : Fin 2, ∀ j : Fin 3,
    value ⟨i.val+4,by omega⟩ j = decide (j ≠ 0) := by decide

theorem boundary_side : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    Side (direction s (baseDirection i j)) (boundary i j s) := by decide

theorem zero_exit_clear : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    value i j = false → exitCheck (paths i s) (term i j) (tip i j s) (boundary i j s) = true := by decide

theorem zero_interior : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    value i j = false →
      ((paths i s).getD (term i j) []).head? ≠ some (tip i j s) ∧
      ((paths i s).getD (term i j) []).getLast? ≠ some (tip i j s) := by decide

theorem one_endpoint_free : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    value i j = true →
      ((paths i s).getD (term i j) []).getLast? = some (tip i j s) ∧
      lastFree (paths i s) (term i j) = true := by decide

theorem one_outward : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8,
    value i j = true →
      let p := (paths i s).getD (term i j) []
      outward (direction s (baseDirection i j)) (p.getD (p.length-2) (0,0)) (tip i j s) := by decide

theorem one_tails_clear : ∀ i : Fin 6, ∀ j : Fin 3, ∀ s : Fin 8, ∀ side : Bool,
    value i j = true → exitCheck (paths i s) (term i j) (tip i j s)
      (tail (direction s (baseDirection i j)) (tip i j s) side) = true := by decide

#print axioms variable_value
#print axioms clause_value
#print axioms boundary_side
#print axioms zero_exit_clear
#print axioms zero_interior
#print axioms one_endpoint_free
#print axioms one_outward
#print axioms one_tails_clear

end CPGCoreTemplatePorts
