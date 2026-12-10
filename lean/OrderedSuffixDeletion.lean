import OrderedEdgeDeletion
import PlanarDeleteSuffix

/-! Iterated auxiliary-edge deletion preserves the exact first-return
relation to the original rotation, not just planar graph existence. -/

set_option autoImplicit false

namespace CPGOrderedSuffixDeletion
open CPGOrderedPlanarity CPGPlanarDeleteSuffix

theorem ordered_prefix {V : Type} (es ts : List (V × V)) (source : Nat → Nat)
    (ht : ∀ e ∈ ts, e.1 ≠ e.2 ∧ Incident es e.1 ∧ Incident es e.2)
    (h : Ordered (es ++ ts) source) : Ordered es source := by
  induction ts using List.reverseRecOn with
  | nil => simpa using h
  | @append_singleton ts e ih =>
    have he := ht e (by simp)
    obtain ⟨dp,hp⟩ := incident_dart (incident_append he.2.1 ts)
    obtain ⟨dq,hq⟩ := incident_dart (incident_append he.2.2 ts)
    apply ih
    · intro f hf
      exact ht f (List.mem_append_left _ hf)
    · exact CPGOrderedEdgeDeletion.delete_last (es ++ ts) e.1 e.2 source he.1 dp dq hp hq
        (by simpa only [List.append_assoc,Prod.mk.eta] using h)

#print axioms ordered_prefix

end CPGOrderedSuffixDeletion
