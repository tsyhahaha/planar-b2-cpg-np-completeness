import PolylineGeometry
import Mathlib.Data.Fintype.EquivFin

/-! A drawing may first be built on meaningful vertex labels, then relabeled
by a finite index set without changing its geometry. -/

set_option autoImplicit false

namespace CPGPolyline

open CPGSegmentDirections

structure IndexedDrawing (V : Type) where
  path : V → GridPath
  adj : V → V → Bool
  no_loop : ∀ v, adj v v = false
  adjacency : ∀ v w, v ≠ w →
    (adj v w = true ↔ ∃ p, p ∈ (path v).piece.trace ∧ p ∈ (path w).piece.trace)
  edge_disjoint : ∀ v w, v ≠ w → ∀ p,
    Disjoint ((path v).piece.dirs p) ((path w).piece.dirs p)
  touch_only : ∀ v w, v ≠ w → ∀ p,
    p ∈ (path v).piece.trace → p ∈ (path w).piece.trace →
    (∃ b, p = (path v).endpoint b) ∨ (∃ b, p = (path w).endpoint b)

namespace IndexedDrawing

variable {V : Type} (D : IndexedDrawing V)

def reindex {n : Nat} (e : Fin n ≃ V) : Representation n where
  path := fun v => D.path (e v)
  adj := fun v w => D.adj (e v) (e w)
  no_loop := fun v => D.no_loop (e v)
  adjacency := fun v w h => D.adjacency (e v) (e w) (fun he => h (e.injective he))
  edge_disjoint := fun v w h => D.edge_disjoint (e v) (e w) (fun he => h (e.injective he))
  touch_only := fun v w h => D.touch_only (e v) (e w) (fun he => h (e.injective he))

noncomputable def finite [Fintype V] : Representation (Fintype.card V) :=
  D.reindex (Fintype.equivFin V).symm

def ofRepresentation {n : Nat} (R : Representation n) : IndexedDrawing (Fin n) where
  path := R.path
  adj := R.adj
  no_loop := R.no_loop
  adjacency := R.adjacency
  edge_disjoint := R.edge_disjoint
  touch_only := R.touch_only

#print axioms finite

end IndexedDrawing
end CPGPolyline
