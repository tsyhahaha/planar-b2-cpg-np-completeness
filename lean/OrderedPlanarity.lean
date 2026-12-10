import FirstReturnComposition
import PlanarEdgeErasure

/-! A planar edge-list embedding carrying its exact first-return relation to
one fixed source node permutation on natural-numbered darts. -/

set_option autoImplicit false

namespace CPGOrderedPlanarity
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGFirstReturn

def Ordered {V : Type} (es : List (V × V)) (p : Nat → Nat) : Prop :=
  ∃ G : Hypermap (2*es.length), IsGraphEdge G.edge ∧
    (∀ x y, Orbit G.node x y ↔ halfEdgeEnd es x.val=halfEdgeEnd es y.val) ∧
    G.Planar ∧ Induces p G.node Fin.val

theorem planar {V : Type} {es : List (V × V)} {p : Nat → Nat}
    (h : Ordered es p) : PlanarGraph es := by
  obtain ⟨G,hp,hn,hg,_⟩ := h
  exact ⟨G,hp,hn,hg⟩

theorem of_pointwise {V : Type} (es : List (V × V)) (p : Nat → Nat)
    (G : Hypermap (2*es.length)) (hp : IsGraphEdge G.edge)
    (hn : ∀ x y, Orbit G.node x y ↔ halfEdgeEnd es x.val=halfEdgeEnd es y.val)
    (hg : G.Planar) (ho : ∀ x, p x.val=(G.node x).val) : Ordered es p :=
  ⟨G,hp,hn,hg,induces_of_commute p G.node Fin.val ho⟩

theorem nil {V : Type} (p : Nat → Nat) : Ordered ([] : List (V × V)) p := by
  let G : Hypermap 0 := ⟨id,id,id,fun _ => rfl⟩
  refine ⟨G,(fun d => d.elim0),(fun d => d.elim0),?_,(fun d => d.elim0)⟩
  apply planar_of_bounds G 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_ (by simp)
  simp [Hypermap.componentCount]

#print axioms planar
#print axioms of_pointwise
#print axioms nil

end CPGOrderedPlanarity
