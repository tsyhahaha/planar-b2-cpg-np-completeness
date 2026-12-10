import OwnedSourceDarts

/-! An original dart is retargeted exactly once, to its matching patch leaf.
Already installed patch labels are never changed by a later replacement. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState
open Complexity Complexity.Planar CPGMultiportCommonEnds

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}

namespace Step
variable {done : Finset U} (S : State arity owner order done)
  (v : U) (hv : v∉done) (D : Patch arity owner order v)

theorem old_end (x : Fin S.n) :
    (step S v hv D).ends (Fin.castAdd D.n x)=
      match (S.ports v hv).index x with
      | none => S.ends x
      | some i => Sum.inr (D.label (D.ports.dart i)) := by
  simp only [step,ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds]
  cases (S.ports v hv).index x <;> rfl

theorem old_right (x : Fin S.n) (a : V) (hx : S.ends x=Sum.inr a) :
    (step S v hv D).ends (Fin.castAdd D.n x)=Sum.inr a := by
  rw [old_end]
  have hn := (S.index_none_iff v hv x).mpr (by rw [hx]; exact Sum.inr_ne_inl)
  rw [hn]
  exact hx

theorem fresh_end (x : Fin D.n) :
    (step S v hv D).ends (Fin.natAdd S.n x)=Sum.inr (D.label x) := by
  simp only [step,ends,CPGMultiportCommonEnds.ends,Fin.addCases_right]

end Step

namespace Built
variable {S₀ : State arity owner order ∅} {D : (v : U) → Patch arity owner order v}
  {done : Finset U} {S : State arity owner order done} (h : Built S₀ D S)

theorem end_of_source_port : ∀ (w : U) (i : Fin (arity w)),
    S.ends (h.initialDart (S₀.sourceDart ⟨w,i⟩))=
      if w∈done then Sum.inr ((D w).label ((D w).ports.dart i)) else Sum.inl w := by
  induction h with
  | initial =>
    intro w i
    simpa only [Finset.notMem_empty,ite_false,initialDart,Fin.castLE_refl,State.sourceDart]
      using S₀.port_end w (by simp) i
  | @add done S h v hv ih =>
    intro w i
    rw [h.initialDart_add v hv,Step.old_end]
    by_cases hw : w=v
    · subst w
      rw [← h.remaining_dart v hv i,(S.ports v hv).toPorts.index_dart]
      simp only [Finset.mem_insert_self,ite_true]
    · have hn : (S.ports v hv).index (h.initialDart (S₀.sourceDart ⟨w,i⟩))=none := by
        apply (S.index_none_iff v hv _).mpr
        rw [ih w i]
        split_ifs <;> simp [hw]
      rw [hn,ih w i]
      simp only [Finset.mem_insert,hw,false_or]

noncomputable def sourceTarget (S₀ : State arity owner order ∅) (D : (v : U) → Patch arity owner order v)
    (x : Fin S₀.n) : V :=
  let p := S₀.portEquiv.symm x
  (D p.1).label ((D p.1).ports.dart p.2)

theorem final_initial_end [Fintype U] {S : State arity owner order Finset.univ}
    (h : Built S₀ D S) (x : Fin S₀.n) : S.ends (h.initialDart x)=Sum.inr (sourceTarget S₀ D x) := by
  let p := S₀.portEquiv.symm x
  have hp : S₀.sourceDart p=x := S₀.portEquiv.apply_symm_apply x
  have hh := h.end_of_source_port p.1 p.2
  rw [hp] at hh
  simpa only [Finset.mem_univ,ite_true,sourceTarget,p] using hh

#print axioms end_of_source_port
#print axioms final_initial_end

end Built

#print axioms Step.old_right
#print axioms Step.fresh_end

end CPGMultiportOwnedState
