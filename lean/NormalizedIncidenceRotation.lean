import PlanarNodeOrbits
import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit rotation systems for occurrence normalization. P is the actual
next-occurrence permutation; C is the source clause rotation. The expanded
map has exactly the three incidence edges (old, negative, positive) per
occurrence. No minimum cycle length is assumed. -/

set_option autoImplicit false

namespace CPGNormalizedIncidenceRotation
open Complexity Complexity.Planar CPGPlanarNodeOrbits

variable {n : Nat}

def dart {k : Nat} (o : Fin n) (s : Fin k) : Fin (n*k) := finProdFinEquiv (o,s)

@[simp] theorem dart_val {k : Nat} (o : Fin n) (s : Fin k) :
    (dart o s).val=o.val*k+s.val := by simp [dart,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem dart_injective {k : Nat} {o p : Fin n} {s t : Fin k} :
    dart o s=dart p t ↔ o=p ∧ s=t := by
  simp only [dart,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]

def lift {k : Nat} (f : Fin n × Fin k → Fin n × Fin k) (d : Fin (n*k)) : Fin (n*k) :=
  finProdFinEquiv (f (finProdFinEquiv.symm d))

@[simp] theorem lift_dart {k : Nat} (f : Fin n × Fin k → Fin n × Fin k)
    (o : Fin n) (s : Fin k) : lift f (dart o s)=finProdFinEquiv (f (o,s)) := by
  simp [lift,dart]

theorem lift_val {k : Nat} (f : Fin n × Fin k → Fin n × Fin k)
    (o : Fin n) (s : Fin k) :
    (lift f (dart o s)).val=(f (o,s)).1.val*k+(f (o,s)).2.val := by
  rw [lift_dart]
  exact dart_val _ _

variable (P C : Equiv.Perm (Fin n))

def sourceEdge (d : Fin n × Fin 2) : Fin n × Fin 2 := ![(d.1,1),(d.1,0)] d.2
def sourceNode (d : Fin n × Fin 2) : Fin n × Fin 2 := ![(P.symm d.1,0),(C d.1,1)] d.2
def sourceFace (d : Fin n × Fin 2) : Fin n × Fin 2 := ![(C.symm d.1,1),(P d.1,0)] d.2

def sourceMap : Hypermap (n*2) where
  edge := lift sourceEdge
  node := lift (sourceNode P C)
  face := lift (sourceFace P C)
  edgeK := by
    intro d
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
    change lift (sourceNode P C) (lift (sourceFace P C) (lift sourceEdge (dart o s)))=dart o s
    fin_cases s <;> simp [sourceNode,sourceFace,sourceEdge,lift,dart]

def expandedEdge (d : Fin n × Fin 6) : Fin n × Fin 6 :=
  ![(d.1,1),(d.1,0),(d.1,3),(d.1,2),(d.1,5),(d.1,4)] d.2

def expandedNode (d : Fin n × Fin 6) : Fin n × Fin 6 :=
  ![(P.symm d.1,5),(C d.1,1),(d.1,0),(d.1,4),(d.1,3),(P d.1,2)] d.2

def expandedFace (d : Fin n × Fin 6) : Fin n × Fin 6 :=
  ![(C.symm d.1,1),(d.1,2),(d.1,4),(P.symm d.1,5),(P d.1,0),(d.1,3)] d.2

def expandedMap : Hypermap (n*6) where
  edge := lift expandedEdge
  node := lift (expandedNode P C)
  face := lift (expandedFace P C)
  edgeK := by
    intro d
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
    change lift (expandedNode P C) (lift (expandedFace P C) (lift expandedEdge (dart o s)))=dart o s
    fin_cases s <;> simp [expandedNode,expandedFace,expandedEdge,lift,dart]

theorem source_edge_pairing : IsGraphEdge (sourceMap P C).edge := by
  intro d
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change (lift sourceEdge (dart o s)).val = _
  rw [lift_val]
  fin_cases s <;> norm_num [sourceEdge,dart_val,Nat.add_mod,Nat.mul_mod] <;>
    (try simp only [show Nat.beq 1 0=false from rfl,cond_false]) <;> omega

theorem expanded_edge_pairing : IsGraphEdge (expandedMap P C).edge := by
  intro d
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  change (lift expandedEdge (dart o s)).val = _
  rw [lift_val]
  fin_cases s <;> norm_num [expandedEdge,dart_val,Nat.add_mod,Nat.mul_mod] <;>
    (try simp only [show Nat.beq 1 0=false from rfl,cond_false]) <;> omega

theorem variable_triangle (o : Fin n) :
    (expandedMap P C).node (dart o 0)=dart (P.symm o) 5 ∧
    (expandedMap P C).node (dart (P.symm o) 5)=dart o 2 ∧
    (expandedMap P C).node (dart o 2)=dart o 0 := by
  simp [expandedMap,expandedNode,lift,dart]

theorem implication_pair (o : Fin n) :
    (expandedMap P C).node (dart o 3)=dart o 4 ∧
    (expandedMap P C).node (dart o 4)=dart o 3 := by
  simp [expandedMap,expandedNode,lift,dart]

theorem clause_successor (o : Fin n) :
    (expandedMap P C).node (dart o 1)=dart (C o) 1 := by
  simp [expandedMap,expandedNode,lift,dart]

#print axioms sourceMap
#print axioms expandedMap
#print axioms expanded_edge_pairing
#print axioms variable_triangle

end CPGNormalizedIncidenceRotation
