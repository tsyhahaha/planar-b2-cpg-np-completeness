import PlanarDeleteIncident

/-! Delete an entire suffix of auxiliary edges when each endpoint retains an
incident edge in the unchanged prefix. The deleted edges may be bridges. -/

set_option autoImplicit false

namespace CPGPlanarDeleteSuffix
open Complexity CPGPlanarVertexSplit CPGPlanarDeleteNonbridge

def Incident {V : Type} (es : List (V × V)) (p : V) : Prop :=
  ∃ q, (p,q) ∈ es ∨ (q,p) ∈ es

theorem incident_dart {V : Type} {es : List (V × V)} {p : V} (h : Incident es p) :
    ∃ d : Fin (2*es.length), endOf es d=p := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨d,_,hd,_⟩ := adjacent_endpoints es hq
  exact ⟨d,hd⟩

theorem incident_append {V : Type} {es : List (V × V)} {p : V}
    (h : Incident es p) (ts : List (V × V)) : Incident (es ++ ts) p := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,hq.elim (fun h => Or.inl (List.mem_append_left ts h))
    (fun h => Or.inr (List.mem_append_left ts h))⟩

theorem planar_prefix {V : Type} (es ts : List (V × V))
    (ht : ∀ e ∈ ts, e.1 ≠ e.2 ∧ Incident es e.1 ∧ Incident es e.2)
    (hp : PlanarGraph (es ++ ts)) : PlanarGraph es := by
  induction ts using List.reverseRecOn with
  | nil => simpa using hp
  | @append_singleton ts e ih =>
    have he := ht e (by simp)
    obtain ⟨dp,hp'⟩ := incident_dart (incident_append he.2.1 ts)
    obtain ⟨dq,hq'⟩ := incident_dart (incident_append he.2.2 ts)
    apply ih
    · intro f hf
      exact ht f (List.mem_append_left _ hf)
    · exact CPGPlanarDeleteIncident.planar_delete_last (es ++ ts) e.1 e.2 he.1 dp dq hp' hq'
        (by simpa only [List.append_assoc,Prod.mk.eta] using hp)

#print axioms incident_dart
#print axioms incident_append
#print axioms planar_prefix

end CPGPlanarDeleteSuffix
