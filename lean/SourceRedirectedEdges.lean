import SourceSubdivisionFamily

/-! Identify all redirected original edges in the actual subdivision family.
The initial assembly's dart classification distinguishes incidence darts from
patch edges; adjacency alone is not used to infer dart identity. -/

set_option autoImplicit false

namespace CPGSourceRedirectedEdges
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourceConnectorSelection CPGSourceSubdivisionInitial

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))

def TailEdge (u v : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ r : Fin (occurrenceCount f*3),
    ((F.satInput.normalized P).connector r 4=u ∧ (F.satInput.normalized P).connector r 5=v) ∨
    ((F.satInput.normalized P).connector r 5=u ∧ (F.satInput.normalized P).connector r 4=v)

def ActiveEdge (u v : (F.satInput.normalized P).Vertex) : Prop :=
  CPGCorePatchCoverage.Active (F.satInput.normalized P) u ∧
  CPGCorePatchCoverage.Active (F.satInput.normalized P) v ∧
  (F.satInput.normalized P).adj u v=true

variable (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)

def End (x : Fin S.n) (u : (F.satInput.normalized P).Vertex) : Prop :=
  CPGSubdivisionFamily.OriginalEnd S.toSubdivision (chosen F P C hc hg h) (fresh F P) x u

theorem end_selected (r : Fin (occurrenceCount f*3)) (u : (F.satInput.normalized P).Vertex) :
    End F P C hc hg h (chosen F P C hc hg h r) u ↔ (F.satInput.normalized P).connector r 4=u := by
  constructor
  · rintro (⟨s,hs,hu⟩|⟨hs,_⟩)
    · have he : s=r := chosen_injective F P C hc hg h hs
      subst s
      exact hu
    · exact False.elim (hs r rfl)
  · intro hu
    exact Or.inl ⟨r,rfl,hu⟩

theorem end_unselected (x : Fin S.n) (hx : ∀ r, chosen F P C hc hg h r≠x)
    (u : (F.satInput.normalized P).Vertex) :
    End F P C hc hg h x u ↔ S.toSubdivision.label x=u := by
  constructor
  · rintro (⟨r,hr,_⟩|⟨_,hu⟩)
    · exact False.elim (hx r hr)
    · exact hu
  · intro hu
    exact Or.inr ⟨hx,hu⟩

theorem end_partner (r : Fin (occurrenceCount f*3)) (u : (F.satInput.normalized P).Vertex) :
    End F P C hc hg h (S.map.edge (chosen F P C hc hg h r)) u ↔
      (F.satInput.normalized P).connector r 5=u := by
  rw [end_unselected F P C hc hg h _ (fun s => Ne.symm (chosen_partner_ne F P C hc hg h r s))]
  rw [chosen_partner_label]

theorem chosen_ne_of_adj (x : Fin S.n)
    (hx : (F.satInput.normalized P).adj (S.toSubdivision.label x)
      (S.toSubdivision.label (S.map.edge x))=true) (r : Fin (occurrenceCount f*3)) :
    chosen F P C hc hg h r≠x := by
  intro he
  erw [←he,chosen_label,chosen_partner_label] at hx
  simp [CPGSATCore.Instance.adj,CPGSATCore.Instance.connector,CPGConnector.adjacent] at hx

theorem unselected_pair (x : Fin S.n)
    (hx : (F.satInput.normalized P).adj (S.toSubdivision.label x)
      (S.toSubdivision.label (S.map.edge x))=true) :
    (∀ r, chosen F P C hc hg h r≠x) ∧
      (∀ r, chosen F P C hc hg h r≠S.map.edge x) := by
  refine ⟨chosen_ne_of_adj F P C hc hg h x hx,?_⟩
  apply chosen_ne_of_adj F P C hc hg h (S.map.edge x)
  rw [CPGPlanarMapTransfer.graphEdge_involutive S.pairing x,CPGSATCore.Instance.symmetric]
  exact hx

theorem ends_of_adj (x : Fin S.n)
    (hx : (F.satInput.normalized P).adj (S.toSubdivision.label x)
      (S.toSubdivision.label (S.map.edge x))=true)
    (u v : (F.satInput.normalized P).Vertex) :
    (End F P C hc hg h x u ∧ End F P C hc hg h (S.map.edge x) v) ↔
      (S.toSubdivision.label x=u ∧ S.toSubdivision.label (S.map.edge x)=v) := by
  obtain ⟨hl,hr⟩ := unselected_pair F P C hc hg h x hx
  rw [end_unselected F P C hc hg h x hl,end_unselected F P C hc hg h (S.map.edge x) hr]

theorem initial_dart_cases (x : Fin S.n) :
    (∃ r, x=chosen F P C hc hg h r ∨ x=S.map.edge (chosen F P C hc hg h r)) ∨
      ActiveEdge F P (S.toSubdivision.label x) (S.toSubdivision.label (S.map.edge x)) := by
  rcases h.classify_dart x with ⟨z,rfl⟩|⟨v,_,y,hy,he⟩
  · obtain ⟨r,hz|hz⟩ := select_cover P C z
    · exact Or.inl ⟨r,Or.inl (congrArg h.initialDart hz)⟩
    · exact Or.inl ⟨r,Or.inr ((congrArg h.initialDart hz).trans (h.initialDart_edge (select f r)).symm)⟩
  · have hu := (S.subdivision_label_iff x _).mpr hy
    have hv := (S.subdivision_label_iff (S.map.edge x) _).mpr he
    exact Or.inr ((CPGSourcePatchEdgeShape.patch_edges_iff F P C hc _ _).mp ⟨v,y,hu.symm,hv.symm⟩)

theorem redirected_edges_iff (u v : (F.satInput.normalized P).Vertex) :
    (∃ x : Fin S.n, End F P C hc hg h x u ∧ End F P C hc hg h (S.map.edge x) v) ↔
      TailEdge F P u v ∨ ActiveEdge F P u v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    rcases initial_dart_cases F P C hc hg h x with ⟨r,hr|hr⟩|hp
    · subst x
      exact Or.inl ⟨r,Or.inl ⟨(end_selected F P C hc hg h r u).mp hu,
        (end_partner F P C hc hg h r v).mp hv⟩⟩
    · subst x
      rw [CPGPlanarMapTransfer.graphEdge_involutive S.pairing] at hv
      exact Or.inl ⟨r,Or.inr ⟨(end_partner F P C hc hg h r u).mp hu,
        (end_selected F P C hc hg h r v).mp hv⟩⟩
    · obtain ⟨hl,hr⟩ := (ends_of_adj F P C hc hg h x hp.2.2 u v).mp ⟨hu,hv⟩
      exact Or.inr (by rw [←hl,←hr]; exact hp)
  · rintro (⟨r,⟨hu,hv⟩|⟨hu,hv⟩⟩|hp)
    · exact ⟨chosen F P C hc hg h r,(end_selected F P C hc hg h r u).mpr hu,
        (end_partner F P C hc hg h r v).mpr hv⟩
    · refine ⟨S.map.edge (chosen F P C hc hg h r),(end_partner F P C hc hg h r u).mpr hu,?_⟩
      rw [CPGPlanarMapTransfer.graphEdge_involutive S.pairing]
      exact (end_selected F P C hc hg h r v).mpr hv
    · obtain ⟨x,hu,hv⟩ := (CPGSourceSubdivisionInitial.adj_iff F P C hc hg h u v).mpr (Or.inr hp)
      have hx : (F.satInput.normalized P).adj (S.toSubdivision.label x)
          (S.toSubdivision.label (S.map.edge x))=true := by erw [hu,hv]; exact hp.2.2
      exact ⟨x,(ends_of_adj F P C hc hg h x hx u v).mpr ⟨hu,hv⟩⟩

#print axioms end_selected
#print axioms end_unselected
#print axioms end_partner
#print axioms chosen_ne_of_adj
#print axioms unselected_pair
#print axioms ends_of_adj
#print axioms initial_dart_cases
#print axioms redirected_edges_iff

end CPGSourceRedirectedEdges
