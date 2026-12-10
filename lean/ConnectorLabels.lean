import ConnectorChain
import ConnectorObstruction

/-! Flipping the geometric traversal only relabels the fixed seven-vertex
connector. The five internal vertices remain exactly labels 1 through 5. -/

set_option autoImplicit false

namespace CPGConnectorChain
open CPGCoordinateCertificate CPGVariableCyclePaths

def label (rev : Bool) (i : Fin 7) : Fin 7 := if rev then ⟨6-i.val,by omega⟩ else i
def internal (rev : Bool) (i : Fin 5) : Fin 7 := label rev ⟨i.val+1,by omega⟩

theorem label_twice : ∀ rev i, label rev (label rev i) = i := by decide

theorem label_injective (rev : Bool) : Function.Injective (label rev) :=
  Function.Involutive.injective (label_twice rev)

theorem label_adjacency : ∀ rev i j,
    CPGConnector.adjacent (label rev i) (label rev j) = CPGConnector.adjacent i j := by decide

theorem internal_adjacency : ∀ rev i j,
    CPGConnector.adjacent (internal rev i) (internal rev j) =
      decide (i.val+1 = j.val ∨ j.val+1 = i.val) := by decide

theorem internal_bounds : ∀ rev i, 0 < (internal rev i).val ∧ (internal rev i).val < 6 := by decide

theorem terminal_adjacency : ∀ rev i,
    CPGConnector.adjacent (label rev 0) (internal rev i) = decide (i = 0) ∧
    CPGConnector.adjacent (label rev 6) (internal rev i) = decide (i = 4) := by decide

theorem Data.contact_adjacency (C : Data) (h : C.Valid) (rev : Bool) (i j : Fin 5) (hne : i ≠ j) :
    (∃ q, Trace (C.path i) q ∧ Trace (C.path j) q) ↔
      CPGConnector.adjacent (internal rev i) (internal rev j) = true := by
  rw [internal_adjacency,decide_eq_true_eq]
  have hv : i.val ≠ j.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hij|hji
  · constructor
    · rintro ⟨q,hq⟩
      exact Or.inl ((h.contact i j hij q).mp hq).1.symm
    · intro hh
      refine ⟨C.node j.castSucc,(h.contact i j hij _).mpr ⟨?_,rfl⟩⟩
      omega
  · constructor
    · rintro ⟨q,hq⟩
      exact Or.inr ((h.contact j i hji q).mp hq.symm).1.symm
    · intro hh
      have ht := (h.contact j i hji (C.node i.castSucc)).mpr ⟨by omega,rfl⟩
      exact ⟨C.node i.castSucc,ht.symm⟩

#print axioms label_adjacency
#print axioms internal_bounds
#print axioms terminal_adjacency
#print axioms Data.contact_adjacency

end CPGConnectorChain
