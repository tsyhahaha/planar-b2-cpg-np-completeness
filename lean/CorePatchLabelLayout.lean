import CorePatchOwners

/-! Finite leaf ports have the original connector stub labels 1 and 5.
The three internal connector positions are absent from every patch label,
so subsequent ordinary subdivisions can introduce them without collisions. -/

set_option autoImplicit false

namespace CPGCorePatchLabelLayout
open CPGSATCore CPGCoreOccurrenceInterfaces CPGCorePatchOwners CPGCorePortPatches

theorem positive_port_index (i : Fin 3) :
    CPGCorePatchOwners.Variable.decode (VariablePositive.EN (VariablePositive.ports.dart i))=Sum.inr (Sum.inr i) := by
  fin_cases i <;> decide

theorem negative_port_index (i : Fin 3) :
    CPGCorePatchOwners.Variable.decode (VariableNegative.EN (VariableNegative.ports.dart i))=Sum.inr (Sum.inr i) := by
  fin_cases i <;> decide

theorem binary_port_index (i : Fin 2) :
    CPGCorePatchOwners.Clause.decode 2 (ClauseTwo.EN (ClauseTwo.ports.dart i))=Sum.inr (Sum.inr i) := by
  fin_cases i <;> decide

theorem ternary_port_index (i : Fin 3) :
    CPGCorePatchOwners.Clause.decode 3 (ClauseThree.EN (ClauseThree.ports.dart i))=Sum.inr (Sum.inr i) := by
  fin_cases i <;> decide

theorem reverse_port_index (i : Fin 3) :
    CPGCorePatchOwners.Clause.decode 3 (ClauseThreeReverse.EN (ClauseThreeReverse.ports.dart i))=Sum.inr (Sum.inr i) := by
  fin_cases i <;> decide

variable {nv nc no : Nat} {I : Instance nv nc no}

theorem positive_port_label {v : Fin nv} (D : CPGCoreOccurrenceInterfaces.Variable I v) (i : Fin 3) :
    CPGCorePatchOwners.Variable.label D (VariablePositive.EN (VariablePositive.ports.dart i))=
      I.connector (D.occurrence i) 1 := by
  unfold CPGCorePatchOwners.Variable.label
  rw [positive_port_index]
  rfl

theorem negative_port_label {v : Fin nv} (D : CPGCoreOccurrenceInterfaces.Variable I v) (i : Fin 3) :
    CPGCorePatchOwners.Variable.label D (VariableNegative.EN (VariableNegative.ports.dart i))=
      I.connector (D.occurrence i) 1 := by
  unfold CPGCorePatchOwners.Variable.label
  rw [negative_port_index]
  rfl

theorem binary_port_label {c : Fin nc} (D : CPGCoreOccurrenceInterfaces.Clause I c 2) (i : Fin 2) :
    CPGCorePatchOwners.Clause.label D (ClauseTwo.EN (ClauseTwo.ports.dart i))=
      I.connector (D.occurrence i) 5 := by
  unfold CPGCorePatchOwners.Clause.label
  rw [binary_port_index]
  rfl

theorem ternary_port_label {c : Fin nc} (D : CPGCoreOccurrenceInterfaces.Clause I c 3) (i : Fin 3) :
    CPGCorePatchOwners.Clause.label D (ClauseThree.EN (ClauseThree.ports.dart i))=
      I.connector (D.occurrence i) 5 := by
  unfold CPGCorePatchOwners.Clause.label
  rw [ternary_port_index]
  rfl

theorem reverse_port_label {c : Fin nc} (D : CPGCoreOccurrenceInterfaces.Clause I c 3) (i : Fin 3) :
    CPGCorePatchOwners.Clause.label D (ClauseThreeReverse.EN (ClauseThreeReverse.ports.dart i))=
      I.connector (D.occurrence i) 5 := by
  unfold CPGCorePatchOwners.Clause.label
  rw [reverse_port_index]
  rfl

theorem variable_reserved {v : Fin nv} (D : CPGCoreOccurrenceInterfaces.Variable I v)
    (x : Fin 11) (o : Fin no) (k : Fin 7) (hl : 2 ≤ k.val) (hu : k.val<5) :
    CPGCorePatchOwners.Variable.label D x≠I.connector o k := by
  intro h
  unfold CPGCorePatchOwners.Variable.label at h
  generalize CPGCorePatchOwners.Variable.decode x=z at h
  rcases z with a|i|i <;>
    simp only [CPGCorePatchOwners.Variable.relabel,Instance.connector,Sum.inl_ne_inr,
      Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff] at h
  · have hh := h.2
    change 0=k.val at hh
    omega
  · have hh := h.2
    change 1=k.val at hh
    omega

theorem clause_reserved {c : Fin nc} {r : Nat} (D : CPGCoreOccurrenceInterfaces.Clause I c r)
    (x : Fin (10+r)) (o : Fin no) (k : Fin 7) (hl : 2 ≤ k.val) (hu : k.val<5) :
    CPGCorePatchOwners.Clause.label D x≠I.connector o k := by
  intro h
  unfold CPGCorePatchOwners.Clause.label at h
  generalize CPGCorePatchOwners.Clause.decode r x=z at h
  rcases z with a|i|i
  · simp [CPGCorePatchOwners.Clause.relabel,Instance.connector] at h
  · simp only [CPGCorePatchOwners.Clause.relabel,CPGCorePatchOwners.Clause.tip] at h
    split_ifs at h
    · simp only [Instance.connector,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff] at h
      have hh := h.2
      change 6=k.val at hh
      omega
    · simp [Instance.connector,Instance.terminator] at h
  · simp only [CPGCorePatchOwners.Clause.relabel,Instance.connector,Sum.inr.injEq,
      Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff] at h
    have hh := h.2
    change 5=k.val at hh
    omega

#print axioms positive_port_label
#print axioms negative_port_label
#print axioms binary_port_label
#print axioms ternary_port_label
#print axioms reverse_port_label
#print axioms variable_reserved
#print axioms clause_reserved

end CPGCorePatchLabelLayout
