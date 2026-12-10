import SourceSingleConnectorSplit
import SubdivisionFamilyEdges

/-! Complete the subdivision family for the actual assembled source.
The final planar map has an exact edge description in terms of redirected
original endpoints and connector prefix edges. Identification with the entire
original core adjacency is a separate, still necessary theorem. -/

set_option autoImplicit false

namespace CPGSourceSubdivisionFamily
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourceConnectorSelection CPGSourceSubdivisionInitial

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))

def PrefixEdge (u v : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ r : Fin (occurrenceCount f*3), ∃ i : Fin 3,
    ((F.satInput.normalized P).connector r ⟨i.val+1,by have := i.isLt; omega⟩=u ∧
      (F.satInput.normalized P).connector r ⟨i.val+2,by have := i.isLt; omega⟩=v) ∨
    ((F.satInput.normalized P).connector r ⟨i.val+2,by have := i.isLt; omega⟩=u ∧
      (F.satInput.normalized P).connector r ⟨i.val+1,by have := i.isLt; omega⟩=v)

variable (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)

abbrev Family (done : Finset (Fin (occurrenceCount f*3))) :=
  CPGSubdivisionFamily.Frame S.toSubdivision (chosen F P C hc hg h) (fresh F P) done

def FamilyBuilt {done : Finset (Fin (occurrenceCount f*3))}
    (T : Family F P C hc hg h done) : Prop :=
  CPGSubdivisionFamily.Built S.toSubdivision (chosen F P C hc hg h) (fresh F P)
    (chosen_nonfixed F P C hc hg h) (chosen_injective F P C hc hg h)
    (fresh_injective F P) (fresh_unused F P C hc hg h) T

theorem exists_full : ∃ T : Family F P C hc hg h Finset.univ, FamilyBuilt F P C hc hg h T :=
  CPGSubdivisionFamily.exists_full S.toSubdivision (chosen F P C hc hg h) (fresh F P)
    (chosen_nonfixed F P C hc hg h) (chosen_injective F P C hc hg h)
    (fresh_injective F P) (fresh_unused F P C hc hg h)

variable (T : Family F P C hc hg h Finset.univ)

theorem selected_label (r : Fin (occurrenceCount f*3)) :
    T.state.label (T.old (chosen F P C hc hg h r))=(F.satInput.normalized P).connector r 4 :=
  T.full_selected r

theorem partner_label (r : Fin (occurrenceCount f*3)) :
    T.state.label (T.old (S.map.edge (chosen F P C hc hg h r)))=(F.satInput.normalized P).connector r 5 := by
  rw [T.other _ (fun s => Ne.symm (chosen_partner_ne F P C hc hg h r s))]
  exact chosen_partner_label F P C hc hg h r

theorem connector_edge (r : Fin (occurrenceCount f*3)) :
    T.state.Adj ((F.satInput.normalized P).connector r 4) ((F.satInput.normalized P).connector r 5) := by
  refine ⟨T.old (chosen F P C hc hg h r),selected_label F P C hc hg h T r,?_⟩
  erw [T.edge]
  exact partner_label F P C hc hg h T r

theorem adj_iff (ht : FamilyBuilt F P C hc hg h T) (u v : (F.satInput.normalized P).Vertex) :
    T.state.Adj u v ↔
      (∃ z : Fin S.n,
        CPGSubdivisionFamily.OriginalEnd S.toSubdivision (chosen F P C hc hg h) (fresh F P) z u ∧
        CPGSubdivisionFamily.OriginalEnd S.toSubdivision (chosen F P C hc hg h) (fresh F P) (S.map.edge z) v) ∨
      PrefixEdge F P u v := by
  rw [CPGSubdivisionFamily.Built.full_adj_iff ht]
  apply or_congr Iff.rfl
  unfold PrefixEdge
  apply exists_congr
  intro r
  unfold CPGSubdivisionTriple.ChainEdge
  simp only [CPGSourceSingleConnectorSplit.point_eq]
  rfl

theorem exists_graph :
    ∃ es : List ((F.satInput.normalized P).Vertex × (F.satInput.normalized P).Vertex),
      PlanarGraph es ∧ ∀ u v, ((u,v)∈es ∨ (v,u)∈es) ↔
        (∃ z : Fin S.n,
          CPGSubdivisionFamily.OriginalEnd S.toSubdivision (chosen F P C hc hg h) (fresh F P) z u ∧
          CPGSubdivisionFamily.OriginalEnd S.toSubdivision (chosen F P C hc hg h) (fresh F P) (S.map.edge z) v) ∨
        PrefixEdge F P u v := by
  obtain ⟨T,ht⟩ := exists_full F P C hc hg h
  obtain ⟨es,hp,he⟩ := T.state.exists_graph
  exact ⟨es,hp,fun u v => (he u v).trans (adj_iff F P C hc hg h T ht u v)⟩

#print axioms exists_full
#print axioms selected_label
#print axioms partner_label
#print axioms connector_edge
#print axioms adj_iff
#print axioms exists_graph

end CPGSourceSubdivisionFamily
