import SATNormalization
import AttachedCoreSoundness

/-! Full reverse implication from the actual normalized augmented graph to
the original source formula. No bend or free-endpoint assumption is added. -/

set_option autoImplicit false

namespace CPGSATNormalization.Input

variable {nv nc no : Nat} (S : Input nv nc no) (P : Equiv.Perm (Fin no))

theorem full_drawing_implies_source
    (same : ∀ o, S.source.var (P o) = S.source.var o)
    (reaches : ∀ o p, S.source.var o = S.source.var p → ∃ n : Nat, P^[n] o = p)
    (D : CPGSATCore.FullDrawing (S.normalized P)) : S.source.Satisfiable :=
  (S.source_satisfiable_iff P same reaches).mp D.source_satisfiable

#print axioms full_drawing_implies_source

end CPGSATNormalization.Input
