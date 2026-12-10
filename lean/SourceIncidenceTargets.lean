import SourcePatchStubLabels
import OwnedDartEnds

/-! Original incidence edges are retargeted to connector positions 1 and 5,
including the reversed orientation of positive implication incidences. -/

set_option autoImplicit false

namespace CPGSourceIncidenceTargets
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourcePatchStubLabels

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

def endpoint (d : Fin (occurrenceCount f*6)) : (F.satInput.normalized P).Vertex :=
  let z := finProdFinEquiv.symm d
  let I := F.satInput.normalized P
  ![I.connector (finProdFinEquiv (z.1,(0 : Fin 3))) 1,
    I.connector (finProdFinEquiv (z.1,(0 : Fin 3))) 5,
    I.connector (finProdFinEquiv (z.1,(1 : Fin 3))) 1,
    I.connector (finProdFinEquiv (z.1,(1 : Fin 3))) 5,
    I.connector (finProdFinEquiv (z.1,(2 : Fin 3))) 5,
    I.connector (finProdFinEquiv (z.1,(2 : Fin 3))) 1] z.2

theorem endpoint_dart (o : Fin (occurrenceCount f)) (s : Fin 6) :
    endpoint F P (dart o s)=
      ![(F.satInput.normalized P).connector (finProdFinEquiv (o,(0 : Fin 3))) 1,
        (F.satInput.normalized P).connector (finProdFinEquiv (o,(0 : Fin 3))) 5,
        (F.satInput.normalized P).connector (finProdFinEquiv (o,(1 : Fin 3))) 1,
        (F.satInput.normalized P).connector (finProdFinEquiv (o,(1 : Fin 3))) 5,
        (F.satInput.normalized P).connector (finProdFinEquiv (o,(2 : Fin 3))) 5,
        (F.satInput.normalized P).connector (finProdFinEquiv (o,(2 : Fin 3))) 1] s := by
  simp only [endpoint,dart,Equiv.symm_apply_apply]

theorem endpoint_port (v : Node f) (i : Fin (arity f v)) :
    endpoint F P ((ports F P C hc v).dart i)=stub F P v i := by
  rcases v with o|j|o
  · change Fin 3 at i
    change endpoint F P (CPGNormalizedVariablePorts.portDart P o i)=
      (F.satInput.normalized P).connector
        (finProdFinEquiv (CPGNormalizedVariablePortMatching.occurrence P o i)) 1
    fin_cases i <;> simp [CPGNormalizedVariablePorts.portDart,
      CPGNormalizedVariablePortMatching.occurrence,endpoint_dart]
  · change Fin f[j].length at i
    change endpoint F P (dart (F.clauseOccurrence j i) 1)=
      (F.satInput.normalized P).connector (finProdFinEquiv (F.clauseOccurrence j i,(0 : Fin 3))) 5
    rw [endpoint_dart]
    rfl
  · change Fin 2 at i
    change endpoint F P (CPGNormalizedImplicationPorts.portDart o i)=
      (F.satInput.normalized P).connector (finProdFinEquiv (CPGNormalizedImplicationPorts.occurrence o i)) 5
    fin_cases i <;> simp [CPGNormalizedImplicationPorts.portDart,
      CPGNormalizedImplicationPorts.occurrence,endpoint_dart]

theorem actual_source_target (hg : (expandedMap P C).Planar) (x : Fin (occurrenceCount f*6)) :
    Built.sourceTarget (CPGSourceInitialState.initial F P C hc hg)
      (CPGSourcePatchCertificates.family F P C hc) x=endpoint F P x := by
  let S₀ := CPGSourceInitialState.initial F P C hc hg
  let p := S₀.portEquiv.symm x
  have hp : (ports F P C hc p.1).dart p.2=x := S₀.portEquiv.apply_symm_apply x
  change (CPGSourcePatchCertificates.family F P C hc p.1).label
    ((CPGSourcePatchCertificates.family F P C hc p.1).ports.dart p.2)=_
  rw [family_stub]
  have he := endpoint_port F P C hc p.1 p.2
  rw [hp] at he
  exact he.symm

theorem edge_dart (o : Fin (occurrenceCount f)) (s : Fin 6) :
    (expandedMap P C).edge (dart o s)=dart o (![1,0,3,2,5,4] s) := by
  change lift expandedEdge (dart o s)=_
  rw [lift_dart]
  fin_cases s <;> rfl

theorem incidence_edges_iff (a b : (F.satInput.normalized P).Vertex) :
    (∃ z : Fin (occurrenceCount f*6), endpoint F P z=a ∧ endpoint F P ((expandedMap P C).edge z)=b) ↔
    ∃ r : Fin (occurrenceCount f*3),
      ((F.satInput.normalized P).connector r 1=a ∧ (F.satInput.normalized P).connector r 5=b) ∨
      ((F.satInput.normalized P).connector r 5=a ∧ (F.satInput.normalized P).connector r 1=b) := by
  constructor
  · rintro ⟨z,ha,hb⟩
    obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective z
    change endpoint F P (dart o s)=a at ha
    change endpoint F P ((expandedMap P C).edge (dart o s))=b at hb
    rw [edge_dart,endpoint_dart] at hb
    rw [endpoint_dart] at ha
    fin_cases s
    · exact ⟨finProdFinEquiv (o,(0 : Fin 3)),Or.inl ⟨ha,hb⟩⟩
    · exact ⟨finProdFinEquiv (o,(0 : Fin 3)),Or.inr ⟨ha,hb⟩⟩
    · exact ⟨finProdFinEquiv (o,(1 : Fin 3)),Or.inl ⟨ha,hb⟩⟩
    · exact ⟨finProdFinEquiv (o,(1 : Fin 3)),Or.inr ⟨ha,hb⟩⟩
    · exact ⟨finProdFinEquiv (o,(2 : Fin 3)),Or.inr ⟨ha,hb⟩⟩
    · exact ⟨finProdFinEquiv (o,(2 : Fin 3)),Or.inl ⟨ha,hb⟩⟩
  · rintro ⟨r,h⟩
    obtain ⟨⟨o,k⟩,rfl⟩ := finProdFinEquiv.surjective r
    fin_cases k <;> rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · refine ⟨dart o (0 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb
    · refine ⟨dart o (1 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb
    · refine ⟨dart o (2 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb
    · refine ⟨dart o (3 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb
    · refine ⟨dart o (5 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb
    · refine ⟨dart o (4 : Fin 6),?_,?_⟩
      · simpa [endpoint_dart] using ha
      · simpa [edge_dart,endpoint_dart] using hb

#print axioms endpoint_port
#print axioms actual_source_target
#print axioms incidence_edges_iff

end CPGSourceIncidenceTargets
