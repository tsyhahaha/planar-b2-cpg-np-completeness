import CoreTemplateSymmetry

/-! The port dihedral action has the correct vertex action on the variable
wheel, and square symmetries preserve the chosen boundary directions. -/

set_option autoImplicit false

namespace CPGCoreTemplateRelabel

open CPGCoordinateCertificate CPGCoreTemplateSymmetry

def vertex (s : Fin 8) (v : Fin 4) : Fin 4 :=
  ⟨(s.val%4 + if s.val < 4 then v.val else 5-v.val)%4, Nat.mod_lt _ (by decide)⟩

theorem vertex_injective : ∀ s : Fin 8, Function.Injective (vertex s) := by decide

theorem cycle_preserved : ∀ s : Fin 8, ∀ u v : Fin 4,
    CPGCycleEndpoint.cycleAdj (vertex s u) (vertex s v) = CPGCycleEndpoint.cycleAdj u v := by decide

theorem port_pair : ∀ s : Fin 8, ∀ p : Fin 4,
    ({vertex s p,vertex s (CPGCycleEndpoint.right p)} : Finset (Fin 4)) =
      {direction s p,CPGCycleEndpoint.right (direction s p)} := by decide

theorem truth_corresponds : ∀ s : Fin 8, ∀ p : Fin 4,
    decide (p.val%2 = 1) =
      ((decide (s.val%2 = 1)) == (decide ((direction s p).val%2 = 0))) := by decide

def Side (d : Fin 4) (p : Point) : Prop :=
  match d.val with
  | 0 => p.2 = -20 ∧ -20 < p.1 ∧ p.1 < 20
  | 1 => p.1 = 20 ∧ -20 < p.2 ∧ p.2 < 20
  | 2 => p.2 = 20 ∧ -20 < p.1 ∧ p.1 < 20
  | _ => p.1 = -20 ∧ -20 < p.2 ∧ p.2 < 20

theorem side_map (s : Fin 8) (d : Fin 4) (p : Point) (h : Side d p) :
    Side (direction s d) (point s p) := by
  fin_cases s <;> fin_cases d <;> simp_all [Side,direction,point] <;> omega

#print axioms port_pair
#print axioms truth_corresponds
#print axioms side_map

end CPGCoreTemplateRelabel
