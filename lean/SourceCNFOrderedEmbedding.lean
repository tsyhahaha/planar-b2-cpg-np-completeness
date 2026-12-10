import SourceClauseRotation
import SourceCNFRotation

/-! One actual planar source-incidence embedding has exactly the variable
occurrence rotation used by the original normalization, with the expected
orientation reversal. The embedding is independent of satisfiability. -/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGBookSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb

def occurrenceDart (f : CNF) (o : Fin (occurrenceCount f)) : Fin (2*(incidenceGraph f).length) :=
  ⟨2*(combOccurrence f o).val,by
    rw [CPGGridFilteredRotation.incidence_length]
    have h := (combOccurrence f o).isLt
    omega⟩

theorem occurrenceDart_rotation {f : CNF} (hc : CombOK f) (o : Fin (occurrenceCount f)) :
    (occurrenceDart f o).val ∈ rot f (occurrenceLiteral f o).var := by
  have h := (leg_in_rot hc (combOccurrence f o).isLt).1
  simpa only [occurrenceDart,vtx_leg (combOccurrence f o).isLt,combOccurrence_variable] using h

theorem occurrenceDart_kept {f : CNF} (hc : CombOK f) (o : Fin (occurrenceCount f)) :
    (occurrenceDart f o).val ∈ ((rot f (occurrenceLiteral f o).var).filter
      (fun d => decide (d < 2*nM f))) := by
  refine List.mem_filter.mpr ⟨occurrenceDart_rotation hc o,?_⟩
  change decide (2*(combOccurrence f o).val < 2*nM f)=true
  apply decide_eq_true
  have h := (combOccurrence f o).isLt
  omega

end CPGBookSource

namespace CPGGridSource
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb Complexity.Planar.Grid
open CPGBookSource CPGGridFilteredRotation CPGFirstReturn

variable (W m : Nat) (bits : Nat → Nat → Bool × Bool)
local notation "f" => gridCNF W m bits
local notation "L" => (book W m bits).layout (gridScale W m bits)
local notation "gnext" => CPGGeometricOccurrenceOrder.next (book W m bits).sat.source.var (L).lower (L).x

theorem actual_ordered_embedding :
    ∃ G : Hypermap (2*(incidenceGraph f).length),
      IsGraphEdge G.edge ∧
      (∀ x y, CPGPlanarNodeOrbits.Orbit G.node x y ↔
        halfEdgeEnd (incidenceGraph f) x.val=halfEdgeEnd (incidenceGraph f) y.val) ∧
      G.Planar ∧ Induces (nxt f) G.node Fin.val ∧
      (∀ d, isCl f d.val → (G.node d).val=nxt f d.val) ∧
      ∀ o : Fin (occurrenceCount f), G.node (occurrenceDart f (gnext o))=occurrenceDart f o := by
  obtain ⟨G,hp,hn,hg,ho,hrot⟩ := grid_embedding W m bits
  refine ⟨G,hp,hn,hg,ho,(fun d hd => CPGSourceClauseRotation.clause_rotation f G ho d hd),?_⟩
  intro o
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact (occurrenceParts (gridCNF W 0 bits) o).1.elim0
  · have hc := gridCNF_combOK (W:=W) hm bits
    let v := (occurrenceLiteral f o).var
    let rs := (rot f v).filter (fun d => decide (d < 2*nM f))
    have hr : (occurrenceDart f (gnext o)).val=rprev rs (occurrenceDart f o).val :=
      actual_occurrence_cycle W m bits o
    have hm' : (occurrenceDart f o).val ∈ rs := occurrenceDart_kept hc o
    have hd : (occurrenceDart f (gnext o)).val ∈ rot f v := by
      rw [hr]
      exact (List.mem_filter.mp (rprev_mem ((rot_nodup hc).filter _) hm')).1
    apply Fin.ext
    rw [hrot v (Formula.literal_nK_bound o) (occurrenceDart f (gnext o)) hd]
    change rnext rs (occurrenceDart f (gnext o)).val=(occurrenceDart f o).val
    rw [hr,rnext_rprev ((rot_nodup hc).filter _) hm']

#print axioms actual_ordered_embedding

end CPGGridSource

namespace CPGSourceCNF
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb Complexity.Planar.Grid
open CPGBookSource CPGFirstReturn

variable (f : CNF)
local notation "g" => gridCNF (variableBound f) f.length (bits f)
local notation "S" => CPGGridSource.book (variableBound f) f.length (bits f)
local notation "L" => (S).layout (CPGGridSource.gridScale (variableBound f) f.length (bits f))

theorem actual_ordered_embedding :
    ∃ G : Hypermap (2*(incidenceGraph g).length),
      IsGraphEdge G.edge ∧
      (∀ x y, CPGPlanarNodeOrbits.Orbit G.node x y ↔
        halfEdgeEnd (incidenceGraph g) x.val=halfEdgeEnd (incidenceGraph g) y.val) ∧
      G.Planar ∧ Induces (nxt g) G.node Fin.val ∧
      (∀ d, isCl g d.val → (G.node d).val=nxt g d.val) ∧
      ∀ o : Fin (occurrenceCount g),
        G.node (occurrenceDart g
          (CPGGeometricOccurrenceOrder.next (S).sat.source.var (L).lower (L).x o))=occurrenceDart g o :=
  CPGGridSource.actual_ordered_embedding (variableBound f) f.length (bits f)

#print axioms CPGBookSource.occurrenceDart_rotation
#print axioms actual_ordered_embedding

end CPGSourceCNF
