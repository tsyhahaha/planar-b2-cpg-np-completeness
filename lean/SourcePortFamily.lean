import FormulaClausePorts
import NormalizedVariablePorts
import NormalizedImplicationPorts
import NormalizedIncidenceGraph

/-! One complete disjoint port family for the actual normalized source map.
All six dart kinds are covered, including singleton cycles and empty inputs. -/

set_option autoImplicit false

namespace CPGSourcePortFamily
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGMultiportBoundary CPGNormalizedIncidenceRotation

abbrev Node (f : CNF) := Fin (occurrenceCount f) ⊕ (Fin f.length ⊕ Fin (occurrenceCount f))

def arity (f : CNF) : Node f → Nat
  | .inl _ => 3
  | .inr (.inl j) => f[j].length
  | .inr (.inr _) => 2

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

noncomputable def ports : (v : Node f) → NodePorts (expandedMap P C) (arity f v)
  | .inl o => CPGNormalizedVariablePorts.ports P C o
  | .inr (.inl j) => CPGFormulaClausePorts.ports F C hc j P
  | .inr (.inr o) => CPGNormalizedImplicationPorts.ports P C o

def endNode : Fin (occurrenceCount f*6) → Node f :=
  CPGNormalizedIncidenceGraph.ends P F.satInput.source.clause

theorem end_dart (o : Fin (occurrenceCount f)) (s : Fin 6) :
    endNode F P (dart o s)=
      ![Sum.inl o,Sum.inr (Sum.inl (F.satInput.source.clause o)),Sum.inl o,
        Sum.inr (Sum.inr o),Sum.inr (Sum.inr o),Sum.inl (P o)] s := by
  simp only [endNode,CPGNormalizedIncidenceGraph.ends,dart,Equiv.symm_apply_apply]

theorem port_end (v : Node f) (i : Fin (arity f v)) :
    endNode F P ((ports F P C hc v).dart i)=v := by
  rcases v with o|j|o
  · change endNode F P (CPGNormalizedVariablePorts.portDart P o i)=Sum.inl o
    change Fin 3 at i
    fin_cases i <;> simp [CPGNormalizedVariablePorts.portDart,end_dart]
  · change endNode F P (dart (F.clauseOccurrence j i) 1)=Sum.inr (Sum.inl j)
    change Fin f[j].length at i
    rw [end_dart]
    change Sum.inr (Sum.inl (F.satInput.source.clause (F.clauseOccurrence j i)))=Sum.inr (Sum.inl j)
    rw [F.clauseOccurrence_clause]
  · change endNode F P (CPGNormalizedImplicationPorts.portDart o i)=Sum.inr (Sum.inr o)
    change Fin 2 at i
    fin_cases i <;> simp [CPGNormalizedImplicationPorts.portDart,end_dart]

theorem disjoint (v w : Node f) (hne : v≠w) (i : Fin (arity f v)) (j : Fin (arity f w)) :
    (ports F P C hc v).dart i≠(ports F P C hc w).dart j := by
  intro h
  have he := congrArg (endNode F P) h
  rw [port_end,port_end] at he
  exact hne he

theorem covers (d : Fin (occurrenceCount f*6)) :
    ∃ v : Node f, ∃ i : Fin (arity f v), (ports F P C hc v).dart i=d := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  fin_cases s
  · exact ⟨.inl o,(0 : Fin 3),rfl⟩
  · let j := F.satInput.source.clause o
    obtain ⟨i,hi⟩ := CPGFormulaClausePortIndex.covers F j o rfl
    refine ⟨.inr (.inl j),i,?_⟩
    change dart (F.clauseOccurrence j i) 1=dart o 1
    exact congrArg (fun x => dart x (1 : Fin 6)) hi
  · exact ⟨.inl o,(2 : Fin 3),rfl⟩
  · exact ⟨.inr (.inr o),(0 : Fin 2),rfl⟩
  · exact ⟨.inr (.inr o),(1 : Fin 2),rfl⟩
  · refine ⟨.inl (P o),(1 : Fin 3),?_⟩
    change dart (P.symm (P o)) 5=dart o 5
    rw [Equiv.symm_apply_apply]

include hc in
theorem node_orbit (x y : Fin (occurrenceCount f*6)) :
    Orbit (expandedMap P C).node x y ↔ endNode F P x=endNode F P y :=
  CPGNormalizedIncidenceGraph.node_orbit_ends P C F.satInput.source.clause hc x y

#print axioms port_end
#print axioms disjoint
#print axioms covers
#print axioms node_orbit

end CPGSourcePortFamily
