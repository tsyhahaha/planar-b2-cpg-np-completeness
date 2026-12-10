import HalfEdgeTable

/-! Convert a paired planar map with exact endpoint orbits into a finite
planar edge list, with a two-way adjacency/dart certificate. -/

set_option autoImplicit false

namespace CPGPairedMapEdgeTable
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGHalfEdgeTable

variable {e : Nat} {V : Type} (G : Hypermap (2*e)) (hp : IsGraphEdge G.edge)

def evenDart (i : Fin e) : Fin (2*e) := ⟨2*i.val,by omega⟩
def oddDart (i : Fin e) : Fin (2*e) := ⟨2*i.val+1,by omega⟩

include hp in
theorem edge_even (i : Fin e) : G.edge (evenDart i)=oddDart i := by
  apply Fin.ext
  have h := hp (evenDart i)
  simpa [evenDart,oddDart,Nat.mul_mod] using h

include hp in
theorem edge_odd (i : Fin e) : G.edge (oddDart i)=evenDart i := by
  apply Fin.ext
  have h := hp (oddDart i)
  simpa [evenDart,oddDart,Nat.mul_mod,Nat.add_mod,show Nat.beq 1 0=false from rfl] using h

include hp in
theorem edge_iff (label : Fin (2*e) → V) (a b : V) :
    ((a,b)∈edges label ∨ (b,a)∈edges label) ↔
    ∃ d : Fin (2*e), label d=a ∧ label (G.edge d)=b := by
  constructor
  · rintro (h|h)
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      refine ⟨evenDart i,congrArg Prod.fst hi,?_⟩
      rw [edge_even G hp]
      exact congrArg Prod.snd hi
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      refine ⟨oddDart i,congrArg Prod.snd hi,?_⟩
      rw [edge_odd G hp]
      exact congrArg Prod.fst hi
  · rintro ⟨d,ha,hb⟩
    let i : Fin e := ⟨d.val/2,by have := d.isLt; omega⟩
    rcases Nat.mod_two_eq_zero_or_one d.val with hz|hz
    · have hd : d=evenDart i := by apply Fin.ext; change d.val=2*(d.val/2); omega
      rw [hd] at ha
      rw [hd,edge_even G hp] at hb
      left
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,Prod.ext ha hb⟩
    · have hd : d=oddDart i := by apply Fin.ext; change d.val=2*(d.val/2)+1; omega
      rw [hd] at ha
      rw [hd,edge_odd G hp] at hb
      right
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,Prod.ext hb ha⟩

include hp in
theorem planar (label : Fin (2*e) → V)
    (hn : ∀ x y, Orbit G.node x y ↔ label x=label y) (hg : G.Planar) : PlanarGraph (edges label) := by
  unfold PlanarGraph
  rw [length]
  refine ⟨G,hp,?_,hg⟩
  intro x y
  rw [end_eq,end_eq,Option.some.injEq]
  exact hn x y

theorem exists_realization {n e : Nat} {V : Type} (G : Hypermap n) (he : n=2*e)
    (hp : IsGraphEdge G.edge) (label : Fin n → V)
    (hn : ∀ x y, Orbit G.node x y ↔ label x=label y) (hg : G.Planar) :
    ∃ es : List (V × V), PlanarGraph es ∧
      ∀ a b, ((a,b)∈es ∨ (b,a)∈es) ↔ ∃ d : Fin n, label d=a ∧ label (G.edge d)=b := by
  subst n
  exact ⟨edges label,planar G hp label hn hg,edge_iff G hp label⟩

#print axioms edge_iff
#print axioms planar
#print axioms exists_realization

end CPGPairedMapEdgeTable
