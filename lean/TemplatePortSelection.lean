import CoreTemplatePorts
import Mathlib.Data.Finset.Max

/-! Computable selection from the finite coverage tables for arbitrary
injective port/direction maps, with the selected terminal truth values. -/

set_option autoImplicit false

namespace CPGTemplatePortSelection
open CPGCoreTemplateCoverage CPGCoreTemplateSymmetry CPGCoreTemplatePorts

def tripleIndex (f : Fin 3 → Fin 4) (hf : Function.Injective f) : Fin 24 :=
  (Finset.univ.filter (fun i => triple i = f)).min' (by
    obtain ⟨i,hi⟩ := triple_complete f hf
    exact ⟨i,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi⟩)

theorem tripleIndex_spec (f : Fin 3 → Fin 4) (hf : Function.Injective f) :
    triple (tripleIndex f hf) = f := by
  have h : (Finset.univ.filter (fun i : Fin 24 => triple i = f)).Nonempty := by
    obtain ⟨i,hi⟩ := triple_complete f hf
    exact ⟨i,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

def selectVariable (truth : Bool) (ports dirs : Fin 3 → Fin 4)
    (hp : Function.Injective ports) (hd : Function.Injective dirs) : VariableChoice :=
  variableChoice truth (tripleIndex ports hp) (tripleIndex dirs hd)

theorem selectVariable_spec (truth : Bool) (ports dirs : Fin 3 → Fin 4)
    (hp : Function.Injective ports) (hd : Function.Injective dirs) :
    let c := selectVariable truth ports dirs hp hd
    decide (c.portMap.val%2 = 1) = truth ∧ ∀ j : Fin 3,
      direction c.portMap (slot c.template (permutation c.matching j)) = ports j ∧
      direction c.spatial (baseDirection ⟨c.template.val,by omega⟩ (permutation c.matching j)) = dirs j := by
  have h := variable_coverage truth (tripleIndex ports hp) (tripleIndex dirs hd)
  exact ⟨h.1,fun j => ⟨(h.2 j).1.trans (congrFun (tripleIndex_spec ports hp) j),
    (h.2 j).2.trans (congrFun (tripleIndex_spec dirs hd) j)⟩⟩

theorem selectVariable_value (truth : Bool) (ports dirs : Fin 3 → Fin 4)
    (hp : Function.Injective ports) (hd : Function.Injective dirs) (j : Fin 3) :
    let c := selectVariable truth ports dirs hp hd
    value ⟨c.template.val,by omega⟩ (permutation c.matching j) =
      (truth == decide ((ports j).val%2 = 0)) := by
  let c := selectVariable truth ports dirs hp hd
  have hs := selectVariable_spec truth ports dirs hp hd
  have hv := CPGCoreTemplateRelabel.truth_corresponds c.portMap
    (slot c.template (permutation c.matching j))
  change decide (c.portMap.val%2 = 1) = truth ∧ _ at hs
  rw [hs.1,(hs.2 j).1] at hv
  exact (variable_value c.template (permutation c.matching j)).trans hv

def selectClause (zero : Fin 3) (dirs : Fin 3 → Fin 4)
    (hd : Function.Injective dirs) : ClauseChoice :=
  clauseChoice zero (tripleIndex dirs hd)

theorem selectClause_spec (zero : Fin 3) (dirs : Fin 3 → Fin 4)
    (hd : Function.Injective dirs) :
    let c := selectClause zero dirs hd
    permutation c.matching zero = 0 ∧ ∀ j : Fin 3,
      direction c.spatial (baseDirection ⟨c.template.val+4,by omega⟩ (permutation c.matching j)) = dirs j := by
  simpa only [selectClause,tripleIndex_spec] using clause_coverage zero (tripleIndex dirs hd)

theorem selectClause_value (zero : Fin 3) (dirs : Fin 3 → Fin 4)
    (hd : Function.Injective dirs) (j : Fin 3) :
    let c := selectClause zero dirs hd
    value ⟨c.template.val+4,by omega⟩ (permutation c.matching j) = decide (j ≠ zero) := by
  let c := selectClause zero dirs hd
  have hs := selectClause_spec zero dirs hd
  change permutation c.matching zero = 0 ∧ _ at hs
  calc
    value ⟨c.template.val+4,by omega⟩ (permutation c.matching j) =
        decide (permutation c.matching j ≠ 0) := clause_value c.template (permutation c.matching j)
    _ = decide (permutation c.matching j ≠ permutation c.matching zero) := by rw [hs.1]
    _ = decide (j ≠ zero) := by
      congr 1
      exact propext (not_congr (matching_injective c.matching).eq_iff)

#print axioms tripleIndex_spec
#print axioms selectVariable_spec
#print axioms selectVariable_value
#print axioms selectClause_spec
#print axioms selectClause_value

end CPGTemplatePortSelection
