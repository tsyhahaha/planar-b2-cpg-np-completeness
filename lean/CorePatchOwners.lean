import CoreOccurrenceInterfaces

/-! Ownership of original SAT-core vertices. Variable patch tips/stubs use
connector positions 0/1; clause patch tips/stubs use 6/5. Positions 2/3/4 are
reserved for the later path subdivisions. -/

set_option autoImplicit false

namespace CPGCorePatchOwners
open CPGSATCore CPGCoreOccurrenceInterfaces

variable {nv nc no : Nat} (I : Instance nv nc no)

def owner : I.Vertex → Fin nv ⊕ Fin nc
  | .inl (v,_) => .inl v
  | .inr (.inl (c,_)) => .inr c
  | .inr (.inr (.inl (o,k))) => if k.val<2 then .inl (I.var o) else .inr (I.clause o)
  | .inr (.inr (.inr d)) => .inr d.val.1

namespace Variable
variable {I : Instance nv nc no} {v : Fin nv} (D : CPGCoreOccurrenceInterfaces.Variable I v)

def relabel : Fin 5 ⊕ (Fin 3 ⊕ Fin 3) → I.Vertex
  | .inl a => .inl (v,a)
  | .inr (.inl i) => I.connector (D.occurrence i) 0
  | .inr (.inr i) => I.connector (D.occurrence i) 1

theorem owner_relabel (x : Fin 5 ⊕ (Fin 3 ⊕ Fin 3)) : owner I (relabel D x)=Sum.inl v := by
  rcases x with a|i|i <;> simp [relabel,owner,Instance.connector,D.var_eq]

theorem relabel_injective : Function.Injective (relabel D) := by
  intro x y h
  rcases x with a|i|i <;> rcases y with b|j|j <;>
    simp_all [relabel,Instance.connector,D.occurrence_injective.eq_iff]

def decode : Fin 11 ≃ Fin 5 ⊕ (Fin 3 ⊕ Fin 3) :=
  (finSumFinEquiv : Fin 5 ⊕ Fin 6 ≃ Fin 11).symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin 5)) (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm)

def label (x : Fin 11) : I.Vertex := relabel D (decode x)

theorem label_injective : Function.Injective (label D) :=
  (relabel_injective D).comp decode.injective

theorem owner_label (x : Fin 11) : owner I (label D x)=Sum.inl v := owner_relabel D _

#print axioms label_injective
#print axioms owner_label

end Variable

namespace Clause
variable {I : Instance nv nc no} {c : Fin nc} {r : Nat} (D : CPGCoreOccurrenceInterfaces.Clause I c r)

def tip (i : Fin 3) : I.Vertex :=
  if hi : i.val<r then I.connector (D.occurrence ⟨i.val,hi⟩) 6
  else I.terminator (D.dummy i (by omega))

def relabel : Fin 7 ⊕ (Fin 3 ⊕ Fin r) → I.Vertex
  | .inl a => .inr (.inl (c,a))
  | .inr (.inl i) => tip D i
  | .inr (.inr i) => I.connector (D.occurrence i) 5

theorem owner_tip (i : Fin 3) : owner I (tip D i)=Sum.inr c := by
  unfold tip
  split <;> simp [owner,Instance.connector,Instance.terminator,
    CPGCoreOccurrenceInterfaces.Clause.dummy,D.clause_eq]

theorem owner_relabel (x : Fin 7 ⊕ (Fin 3 ⊕ Fin r)) : owner I (relabel D x)=Sum.inr c := by
  rcases x with a|i|i
  · rfl
  · exact owner_tip D i
  · simp [relabel,owner,Instance.connector,D.clause_eq]

theorem tip_injective : Function.Injective (tip D) := by
  intro i j h
  unfold tip at h
  split_ifs at h with hi hj
  · have hh : D.occurrence ⟨i.val,hi⟩=D.occurrence ⟨j.val,hj⟩ := by
      simpa only [Instance.connector,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,and_true] using h
    exact Fin.ext (congrArg (fun x : Fin r => x.val) (D.occurrence_injective hh))
  · simp [Instance.connector,Instance.terminator] at h
  · simp [Instance.connector,Instance.terminator] at h
  · have hh : D.dummy i (by omega)=D.dummy j (by omega) := by
      simpa only [Instance.terminator,Sum.inr.injEq] using h
    exact congrArg (fun d : I.Dummy => d.val.2) hh

theorem relabel_injective : Function.Injective (relabel D) := by
  intro x y h
  rcases x with a|i|i <;> rcases y with b|j|j
  · simpa [relabel] using h
  · simp only [relabel,tip] at h
    split_ifs at h <;> simp [Instance.connector,Instance.terminator] at h
  · simp [relabel,Instance.connector] at h
  · simp only [relabel,tip] at h
    split_ifs at h <;> simp [Instance.connector,Instance.terminator] at h
  · exact congrArg (fun i => Sum.inr (Sum.inl i)) (tip_injective D h)
  · simp only [relabel,tip] at h
    split_ifs at h <;> simp [Instance.connector,Instance.terminator] at h
  · simp [relabel,Instance.connector] at h
  · simp only [relabel,tip] at h
    split_ifs at h <;> simp [Instance.connector,Instance.terminator] at h
  · have hh : D.occurrence i=D.occurrence j := by
      simpa only [relabel,Instance.connector,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,and_true] using h
    exact congrArg (fun i => Sum.inr (Sum.inr i)) (D.occurrence_injective hh)

def decode (r : Nat) : Fin (10+r) ≃ Fin 7 ⊕ (Fin 3 ⊕ Fin r) :=
  (finCongr (show 10+r=7+(3+r) by omega)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

def label (x : Fin (10+r)) : I.Vertex := relabel D (decode r x)

theorem label_injective : Function.Injective (label D) :=
  (relabel_injective D).comp (decode r).injective

theorem owner_label (x : Fin (10+r)) : owner I (label D x)=Sum.inr c := owner_relabel D _

#print axioms tip_injective
#print axioms label_injective
#print axioms owner_label

end Clause

end CPGCorePatchOwners
