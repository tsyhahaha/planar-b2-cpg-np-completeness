import SATCoreInterfaces
import VariableWheel
import ClausePort

/-! A drawing of the explicitly computed core, with exactly the free-endpoint
conditions supplied by deletion of attachments. Local wheel/clause conditions
are derived from the graph map rather than assumed separately. -/

set_option autoImplicit false

namespace CPGSATCore

open CPGPolyline

structure Drawing {nv nc no : Nat} (I : Instance nv nc no) where
  size : Nat
  representation : Representation size
  embed : I.Vertex → Fin size
  injective : Function.Injective embed
  shape : ∀ x y, representation.adj (embed x) (embed y) = I.adj x y
  blocked : I.Vertex → Bool
  free : ∀ x, I.needsFree x = true → ∀ w, w ≠ embed x →
    (representation.path (embed x)).endpoint (blocked x) ∉ (representation.path w).piece.trace

namespace Drawing

variable {nv nc no : Nat} {I : Instance nv nc no} (D : Drawing I)

def path (x : I.Vertex) : GridPath := D.representation.path (D.embed x)

theorem ne {x y : I.Vertex} (h : x ≠ y) : D.embed x ≠ D.embed y := fun e => h (D.injective e)

theorem edge {x y : I.Vertex} (h : I.adj x y = true) :
    D.representation.adj (D.embed x) (D.embed y) = true := (D.shape x y).trans h

theorem nonedge {x y : I.Vertex} (h : I.adj x y = false) :
    D.representation.adj (D.embed x) (D.embed y) = false := (D.shape x y).trans h

theorem variable_matching (v : Fin nv) : ∃ side : Fin 4 → Bool,
    (∀ r, (D.path (I.variableCenter v)).endpoint (side r) ∈ (D.path (I.rim v r)).piece.trace) ∧
    Instance.RimMatching side := by
  exact CPGVariableWheel.center_realizes_matching D.representation
    (fun r => D.embed (I.rim v r)) (D.injective.comp (I.rim_injective v))
    (fun r s => (D.shape _ _).trans (I.rim_shape v r s))
    (fun r => D.blocked (I.rim v r))
    (fun r w h => D.free (I.rim v r) (I.rim_needsFree v r) w h)
    (D.embed (I.variableCenter v))
    (fun r => D.ne (Ne.symm (I.rim_ne_center v r)))
    (fun r => D.edge (I.variable_spokes v r))

def ZeroClausePort (c : Fin nc) (i : Fin 3) : Prop :=
  ∀ a, ∃ b, b ≠ D.blocked (I.port c i a) ∧
    (D.path (I.port c i a)).endpoint b ∈ (D.path (I.clauseCenter c)).piece.trace

theorem exists_zero_clause_port (c : Fin nc) : ∃ i, D.ZeroClausePort c i := by
  have ports := CPGClausePort.exists_zero_port D.representation
    (fun x : Fin 3 × Bool => D.embed (I.port c x.1 x.2))
    (D.injective.comp (I.port_injective c)) (D.embed (I.clauseCenter c))
    (fun x => D.ne (Ne.symm (I.port_ne_center c x.1 x.2)))
    (fun i j h a b => (D.shape _ _).trans (I.clause_separate c i j h a b))
    (fun x => D.edge (I.clause_spokes c x.1 x.2))
    (fun x => D.blocked (I.port c x.1 x.2))
    (fun x w h => D.free (I.port c x.1 x.2) (I.port_needsFree c x.1 x.2) w h)
  obtain ⟨i,hi⟩ := ports
  refine ⟨i,?_⟩
  intro a
  obtain ⟨b,hb,hon,_⟩ := hi a
  exact ⟨b,hb,hon⟩

#print axioms variable_matching
#print axioms exists_zero_clause_port

end Drawing
end CPGSATCore
