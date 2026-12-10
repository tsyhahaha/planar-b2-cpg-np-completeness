import SourceCNFOrderedEmbedding
import HypermapReindex
import NormalizedIncidenceRotation

/-! Reindex the actual source-incidence darts by sorted-book occurrence and
endpoint side. This is a bijection, including bottom-page slot reversal. -/

set_option autoImplicit false

namespace CPGSourceOccurrenceDarts
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Comb
open CPGBookSource CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)

noncomputable def incidenceEquiv : Fin (occurrenceCount f*2) ≃ Fin (2*(incidenceGraph f).length) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr F.combOccurrenceEquiv (Equiv.refl (Fin 2)))).trans
    (finProdFinEquiv.trans (finCongr (by rw [CPGGridFilteredRotation.incidence_length]; omega)))

theorem incidenceEquiv_val (o : Fin (occurrenceCount f)) (s : Fin 2) :
    (incidenceEquiv F (dart o s)).val=2*(combOccurrence f o).val+s.val := by
  simp [incidenceEquiv,dart,Formula.combOccurrenceEquiv]
  change s.val+2*(combOccurrence f o).val=2*(combOccurrence f o).val+s.val
  omega

theorem variable_dart (o : Fin (occurrenceCount f)) :
    incidenceEquiv F (dart o 0)=occurrenceDart f o := by
  apply Fin.ext
  rw [incidenceEquiv_val]
  rfl

theorem clause_end (o : Fin (occurrenceCount f)) :
    halfEdgeEnd (incidenceGraph f) (incidenceEquiv F (dart o 1)).val=
      some (Sum.inr (occurrenceParts f o).1.val) := by
  rw [incidenceEquiv_val]
  have he := incidenceGraph_getElem? f (occurrenceParts f o).1.val
    (originalSlot f[(occurrenceParts f o).1] (occurrenceParts f o).2.val)
    (occurrenceParts f o).1.isLt (originalSlot_lt _ (by
      simpa only [sorted_length] using occurrence_valid f o))
  have hb := (halfEdgeEnd_of_getElem? _ _ _ _ he).2
  exact hb

theorem edge_commute (G : Hypermap (2*(incidenceGraph f).length)) (hg : IsGraphEdge G.edge)
    (d : Fin (occurrenceCount f*2)) :
    G.edge (incidenceEquiv F d)=incidenceEquiv F
      (CPGNormalizedIncidenceRotation.lift CPGNormalizedIncidenceRotation.sourceEdge d) := by
  obtain ⟨⟨o,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  apply Fin.ext
  change (G.edge (incidenceEquiv F (dart o s))).val=
    (incidenceEquiv F (lift sourceEdge (dart o s))).val
  rw [hg]
  simp only [incidenceEquiv_val]
  rw [lift_dart]
  fin_cases s <;> change _ = (incidenceEquiv F (dart o _)).val <;>
    rw [incidenceEquiv_val]
  all_goals norm_num [Nat.add_mod,Nat.mul_mod]
  all_goals simp only [show Nat.beq 1 0=false from rfl,cond_false]

theorem reindex_pairing (G : Hypermap (2*(incidenceGraph f).length)) (hg : IsGraphEdge G.edge) :
    IsGraphEdge (CPGHypermapReindex.reindex G (incidenceEquiv F)).edge := by
  intro d
  change ((incidenceEquiv F).symm (G.edge (incidenceEquiv F d))).val=_
  rw [edge_commute F G hg,Equiv.symm_apply_apply]
  exact source_edge_pairing (Equiv.refl _) (Equiv.refl _) d

#print axioms incidenceEquiv_val
#print axioms clause_end
#print axioms reindex_pairing

end CPGSourceOccurrenceDarts
