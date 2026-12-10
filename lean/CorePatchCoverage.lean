import CorePatchOwners

/-! The original vertices outside connector positions 2/3/4 are covered by
their owning variable/clause patches. No dummy or used slot is omitted. -/

set_option autoImplicit false

namespace CPGCorePatchCoverage
open CPGSATCore CPGCoreOccurrenceInterfaces CPGCorePatchOwners

variable {nv nc no : Nat} (I : Instance nv nc no)

def Active : I.Vertex → Prop
  | .inr (.inr (.inl (_,k))) => k.val<2 ∨ 5 ≤ k.val
  | _ => True

namespace Variable
variable {I : Instance nv nc no} {v : Fin nv} (D : CPGCoreOccurrenceInterfaces.Variable I v)

theorem covers_owner (x : I.Vertex) (ho : owner I x=Sum.inl v) :
    ∃ a : Fin 11, CPGCorePatchOwners.Variable.label D a=x := by
  rcases x with ⟨w,a⟩|⟨c,a⟩|⟨o,k⟩|d
  · have hw : w=v := Sum.inl.inj ho
    subst w
    refine ⟨CPGCorePatchOwners.Variable.decode.symm (.inl a),?_⟩
    simp only [CPGCorePatchOwners.Variable.label,Equiv.apply_symm_apply]
    rfl
  · simp [owner] at ho
  · by_cases hk : k.val<2
    · have hov : I.var o=v := by simpa only [owner,if_pos hk,Sum.inl.injEq] using ho
      obtain ⟨i,hi⟩ := D.covers o hov
      have hcases : k=0 ∨ k=1 := by
        have hn : k.val=0 ∨ k.val=1 := by omega
        exact hn.imp Fin.ext Fin.ext
      rcases hcases with rfl|rfl
      · refine ⟨CPGCorePatchOwners.Variable.decode.symm (.inr (.inl i)),?_⟩
        simp only [CPGCorePatchOwners.Variable.label,Equiv.apply_symm_apply]
        change I.connector (D.occurrence i) 0=I.connector o 0
        rw [hi]
      · refine ⟨CPGCorePatchOwners.Variable.decode.symm (.inr (.inr i)),?_⟩
        simp only [CPGCorePatchOwners.Variable.label,Equiv.apply_symm_apply]
        change I.connector (D.occurrence i) 1=I.connector o 1
        rw [hi]
    · simp [owner,hk] at ho
  · simp [owner] at ho

theorem label_active (a : Fin 11) : Active I (CPGCorePatchOwners.Variable.label D a) := by
  unfold CPGCorePatchOwners.Variable.label
  generalize CPGCorePatchOwners.Variable.decode a=z
  rcases z with a|i|i <;> simp [CPGCorePatchOwners.Variable.relabel,Instance.connector,Active]

end Variable

namespace Clause
variable {I : Instance nv nc no} {c : Fin nc} {r : Nat} (D : CPGCoreOccurrenceInterfaces.Clause I c r)

theorem covers_owner (x : I.Vertex) (ho : owner I x=Sum.inr c) (hx : Active I x) :
    ∃ a : Fin (10+r), CPGCorePatchOwners.Clause.label D a=x := by
  rcases x with ⟨v,a⟩|⟨c',a⟩|⟨o,k⟩|d
  · simp [owner] at ho
  · have hc : c'=c := Sum.inr.inj ho
    subst c'
    refine ⟨(CPGCorePatchOwners.Clause.decode r).symm (.inl a),?_⟩
    simp only [CPGCorePatchOwners.Clause.label,Equiv.apply_symm_apply]
    rfl
  · by_cases hk : k.val<2
    · simp [owner,hk] at ho
    · have hoc : I.clause o=c := by simpa only [owner,if_neg hk,Sum.inr.injEq] using ho
      have hlarge : 5 ≤ k.val := hx.resolve_left hk
      obtain ⟨i,hi⟩ := D.covers o hoc
      have hcases : k=5 ∨ k=6 := by
        have hn : k.val=5 ∨ k.val=6 := by have := k.isLt; omega
        exact hn.imp Fin.ext Fin.ext
      rcases hcases with rfl|rfl
      · refine ⟨(CPGCorePatchOwners.Clause.decode r).symm (.inr (.inr i)),?_⟩
        simp only [CPGCorePatchOwners.Clause.label,Equiv.apply_symm_apply]
        change I.connector (D.occurrence i) 5=I.connector o 5
        rw [hi]
      · let j : Fin 3 := ⟨i.val,by rw [← D.slot_eq i]; exact (I.clausePort (D.occurrence i)).isLt⟩
        refine ⟨(CPGCorePatchOwners.Clause.decode r).symm (.inr (.inl j)),?_⟩
        simp only [CPGCorePatchOwners.Clause.label,Equiv.apply_symm_apply,CPGCorePatchOwners.Clause.relabel]
        change CPGCorePatchOwners.Clause.tip D j=I.connector o 6
        unfold CPGCorePatchOwners.Clause.tip
        rw [dif_pos (show j.val<r from i.isLt)]
        change I.connector (D.occurrence i) 6=I.connector o 6
        rw [hi]
  · have hc : d.val.1=c := Sum.inr.inj ho
    have hge : r ≤ d.val.2.val := by
      by_contra hn
      have hi : d.val.2.val<r := by omega
      let i : Fin r := ⟨d.val.2.val,hi⟩
      apply d.property (D.occurrence i)
      apply Prod.ext
      · exact (D.clause_eq i).trans hc.symm
      · apply Fin.ext
        exact D.slot_eq i
    refine ⟨(CPGCorePatchOwners.Clause.decode r).symm (.inr (.inl d.val.2)),?_⟩
    simp only [CPGCorePatchOwners.Clause.label,Equiv.apply_symm_apply,CPGCorePatchOwners.Clause.relabel]
    change CPGCorePatchOwners.Clause.tip D d.val.2=I.terminator d
    unfold CPGCorePatchOwners.Clause.tip
    rw [dif_neg (by omega)]
    congr 1
    apply Subtype.ext
    exact Prod.ext hc.symm rfl

theorem label_active (a : Fin (10+r)) : Active I (CPGCorePatchOwners.Clause.label D a) := by
  unfold CPGCorePatchOwners.Clause.label
  generalize CPGCorePatchOwners.Clause.decode r a=z
  rcases z with a|i|i
  · trivial
  · change Active I (CPGCorePatchOwners.Clause.tip D i)
    unfold CPGCorePatchOwners.Clause.tip
    split_ifs <;> simp [Instance.connector,Instance.terminator,Active]
  · simp [CPGCorePatchOwners.Clause.relabel,Instance.connector,Active]

end Clause

theorem adjacent_owner (x y : I.Vertex) (hx : Active I x) (hy : Active I y)
    (h : I.adj x y=true) : owner I x=owner I y := by
  rcases x with ⟨v,a⟩|⟨c,a⟩|⟨o,a⟩|d <;>
    rcases y with ⟨w,b⟩|⟨c',b⟩|⟨p,b⟩|d' <;>
    simp_all [owner,Instance.adj,Instance.connectorVariable,Instance.connectorClause,
      Instance.terminatorClause,CPGConnector.adjacent,Active]
  all_goals split_ifs <;> (first | rfl | omega)

#print axioms Variable.covers_owner
#print axioms Variable.label_active
#print axioms Clause.covers_owner
#print axioms Clause.label_active
#print axioms adjacent_owner

end CPGCorePatchCoverage
