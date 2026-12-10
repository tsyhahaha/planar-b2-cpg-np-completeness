import OwnedDartEnds

/-! Every installed original incidence dart lies in a nontrivial node cycle.
Later patch replacements preserve this fact, discharging the source-dart
condition needed by ordinary single-vertex subdivision. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState.Built
open Complexity Complexity.Planar

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}
  {S₀ : State arity owner order ∅} {D : (v : U) → Patch arity owner order v}
  {done : Finset U} {S : State arity owner order done} (h : Built S₀ D S)

theorem installed_nonfixed : ∀ w∈done, ∀ i : Fin (arity w),
    S.map.node (h.initialDart (S₀.sourceDart ⟨w,i⟩))≠h.initialDart (S₀.sourceDart ⟨w,i⟩) := by
  induction h with
  | initial => simp
  | @add done S h v hv ih =>
    intro w hw i
    rw [h.initialDart_add v hv]
    change (Step.map S v hv (D v)).node
      (Fin.castAdd (D v).n (h.initialDart (S₀.sourceDart ⟨w,i⟩)))≠_
    rcases Finset.mem_insert.mp hw with hw|hw
    · subst w
      rw [← h.remaining_dart v hv i,Step.map,CPGMultiportSplice.node_old,
        (S.ports v hv).toPorts.index_dart]
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      have hb := ((S.ports v hv).dart i).isLt
      omega
    · have hn : (S.ports v hv).index (h.initialDart (S₀.sourceDart ⟨w,i⟩))=none := by
        apply (S.index_none_iff v hv _).mpr
        rw [h.end_of_source_port]
        simp only [hw,ite_true]
        exact Sum.inr_ne_inl
      rw [Step.map,CPGMultiportSplice.node_old,hn]
      intro he
      exact ih w hw i (Fin.castAdd_inj.mp he)

theorem final_original_nonfixed [Fintype U] {S : State arity owner order Finset.univ}
    (h : Built S₀ D S) (x : Fin S₀.n) : S.map.node (h.initialDart x)≠h.initialDart x := by
  let p := S₀.portEquiv.symm x
  have hp : S₀.sourceDart p=x := S₀.portEquiv.apply_symm_apply x
  have hh := h.installed_nonfixed p.1 (Finset.mem_univ p.1) p.2
  rw [hp] at hh
  exact hh

#print axioms installed_nonfixed
#print axioms final_original_nonfixed

end CPGMultiportOwnedState.Built
