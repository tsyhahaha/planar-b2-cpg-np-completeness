import SourceConnectorSelection
import SubdivisionTriple

/-! Instantiate the exact three-subdivision operation on any chosen actual
connector. This is a one-connector theorem, not yet the whole-family core
planarity theorem. Other connectors keep their position-1 endpoints,
nonfixed darts and unused middle labels. -/

set_option autoImplicit false

namespace CPGSourceSingleConnectorSplit
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation
open CPGSourceConnectorSelection CPGSourceSubdivisionInitial

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)
  (hg : (expandedMap P C).Planar)
  {S : State (arity f) (CPGSourcePatchLabels.owner F P)
    (CPGSourceInitialState.order F P C hc) Finset.univ}
  (h : Built (CPGSourceInitialState.initial F P C hc hg) (CPGSourcePatchCertificates.family F P C hc) S)

private theorem row_injective (r : Fin (occurrenceCount f*3)) : Function.Injective (fresh F P r) := by
  intro i j he
  have hinj := fresh_injective F P
  exact congrArg Prod.snd (@hinj (r,i) (r,j) he)

noncomputable abbrev split (r : Fin (occurrenceCount f*3)) : CPGSubdivisionState.State (F.satInput.normalized P).Vertex :=
  CPGSubdivisionTriple.third S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i)

noncomputable abbrev old (r : Fin (occurrenceCount f*3)) (d : Fin S.n) : Fin (split F P C hc hg h r).n :=
  CPGSubdivisionTriple.old S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i) d

noncomputable abbrev newDart (r : Fin (occurrenceCount f*3)) (i : Fin 3) (y : Fin 2) : Fin (split F P C hc hg h r).n :=
  CPGSubdivisionTriple.fresh S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i) i y

variable (r : Fin (occurrenceCount f*3))
local notation "T" => split F P C hc hg h r
local notation "oldD" => old F P C hc hg h r
local notation "newD" => newDart F P C hc hg h r

theorem old_label (x : Fin S.n) :
    (T).label (oldD x)=(if x=chosen F P C hc hg h r then (F.satInput.normalized P).connector r 4 else S.toSubdivision.label x) :=
  CPGSubdivisionTriple.old_label S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i) x

theorem selected_label : (T).label (oldD (chosen F P C hc hg h r))=(F.satInput.normalized P).connector r 4 := by
  erw [old_label,if_pos rfl]

theorem partner_label : (T).label (oldD (S.map.edge (chosen F P C hc hg h r)))=(F.satInput.normalized P).connector r 5 := by
  erw [old_label,if_neg (chosen_partner_ne F P C hc hg h r r)]
  exact chosen_partner_label F P C hc hg h r

theorem other_label (s : Fin (occurrenceCount f*3)) (hs : s≠r) :
    (T).label (oldD (chosen F P C hc hg h s))=(F.satInput.normalized P).connector s 1 := by
  have hn : chosen F P C hc hg h s≠chosen F P C hc hg h r := fun he => hs (chosen_injective F P C hc hg h he)
  erw [old_label,if_neg hn]
  exact chosen_label F P C hc hg h s

theorem point_eq (i : Fin 4) : CPGSubdivisionTriple.point S.toSubdivision (chosen F P C hc hg h r) (fresh F P r) i=
    (F.satInput.normalized P).connector r ⟨i.val+1,by have := i.isLt; omega⟩ := by
  fin_cases i
  · exact chosen_label F P C hc hg h r
  · rfl
  · rfl
  · rfl

theorem fresh_pair (i : Fin 3) :
    (T).label (newD i 0)=(F.satInput.normalized P).connector r ⟨i.val+1,by have := i.isLt; omega⟩ ∧
    (T).label ((T).map.edge (newD i 0))=(F.satInput.normalized P).connector r ⟨i.val+2,by have := i.isLt; omega⟩ := by
  constructor
  · erw [CPGSubdivisionTriple.fresh_label,if_pos rfl]
    exact point_eq F P C hc hg h r (Fin.castSucc i)
  · erw [CPGSubdivisionTriple.fresh_edge,if_pos rfl,CPGSubdivisionTriple.fresh_label,if_neg (by decide : (1 : Fin 2)≠0)]
    exact point_eq F P C hc hg h r i.succ

theorem remaining_fresh (s : Fin (occurrenceCount f*3)) (hs : s≠r) (i : Fin 3) (x : Fin (T).n) :
    (T).label x≠fresh F P s i := by
  intro he
  rcases CPGSubdivisionTriple.label_support S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i) x with ⟨j,hj⟩|⟨d,hd⟩
  · have hinj := fresh_injective F P
    have hh := @hinj (r,j) (s,i) (hj.symm.trans he)
    exact hs (congrArg Prod.fst hh).symm
  · exact fresh_unused F P C hc hg h d s i (hd.trans he)

theorem original_nonfixed (s : Fin (occurrenceCount f*3)) :
    oldD (chosen F P C hc hg h s)≠(T).map.node (oldD (chosen F P C hc hg h s)) :=
  CPGSubdivisionTriple.old_nonfixed S.toSubdivision (chosen F P C hc hg h r)
    (chosen_nonfixed F P C hc hg h r) (fresh F P r) (row_injective F P r)
    (fun d i => fresh_unused F P C hc hg h d r i) _ (chosen_nonfixed F P C hc hg h s)

#print axioms split
#print axioms old_label
#print axioms selected_label
#print axioms partner_label
#print axioms other_label
#print axioms point_eq
#print axioms fresh_pair
#print axioms remaining_fresh
#print axioms original_nonfixed

end CPGSourceSingleConnectorSplit
