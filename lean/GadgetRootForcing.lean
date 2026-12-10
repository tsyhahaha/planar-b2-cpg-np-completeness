import PolylineGeometry
import CycleEndpointForcing

/-!
Universal endpoint theorem for the 52-vertex graph F: four induced copies of H13
and an induced four-cycle on their roots. This theorem applies to actual simple
segment-chain grid paths and imposes no bend bound. Existence of the particular
B2 drawing remains separately certified by the executable coordinate checker.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace CPGGadget

open CPGPolyline CPGCycleEndpoint

def copy (r : Fin 4) (v : Fin 13) : Fin 52 := ⟨13*r.val+v.val, by omega⟩
def root (r : Fin 4) : Fin 52 := copy r 0
def localVertex (v : Fin 52) : Fin 13 := ⟨v.val%13, Nat.mod_lt _ (by decide)⟩

def adj (v w : Fin 52) : Bool :=
  if v.val/13 = w.val/13 then CPGAssignedContact.Model.baseAdj (localVertex v) (localVertex w)
  else decide (v.val%13 = 0 ∧ w.val%13 = 0 ∧ (v.val/13)%2 ≠ (w.val/13)%2)

theorem copy_injective (r : Fin 4) : Function.Injective (copy r) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 13*r.val+a.val = 13*r.val+b.val at hv
  omega

theorem root_injective : Function.Injective root := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 13*a.val+0 = 13*b.val+0 at hv
  omega

theorem copy_shape : ∀ r : Fin 4, ∀ a b : Fin 13,
    adj (copy r a) (copy r b) = CPGAssignedContact.Model.baseAdj a b := by decide

theorem root_shape : ∀ r s : Fin 4, adj (root r) (root s) = cycleAdj r s := by decide

theorem cycle_edge : ∀ i : Fin 4, adj (root (left i)) (root (right i)) = true := by decide

theorem private_no_cross : ∀ r s : Fin 4, ∀ v : Fin 13, r ≠ s → v ≠ 0 →
    adj (copy r v) (root s) = false := by decide

theorem private_cross_ne : ∀ r s : Fin 4, ∀ v : Fin 13, r ≠ s →
    copy r v ≠ root s := by decide

theorem base_neighbor_nonroot : ∀ v : Fin 13,
    CPGAssignedContact.Model.baseAdj 0 v = true → v ≠ 0 := by decide

theorem private_occupied (R : Representation 52) (shape : R.adj = adj) (r : Fin 4) :
    ∃ b v, v ≠ 0 ∧ (R.path (root r)).endpoint b ∈ (R.path (copy r v)).piece.trace := by
  let S := R.restrict (copy r) (copy_injective r)
  have hS : S.adj = CPGAssignedContact.Model.baseAdj := by
    funext a b
    change R.adj (copy r a) (copy r b) = _
    rw [shape,copy_shape]
  obtain ⟨v,b,he,hmem⟩ := S.base_root_occupied hS
  have he' : CPGAssignedContact.Model.baseAdj 0 v = true := by simpa [hS] using he
  exact ⟨b,v,base_neighbor_nonroot v he',hmem⟩

/-- Every endpoint of every distinguished root meets another path in F. -/
theorem all_root_endpoints_occupied (R : Representation 52) (shape : R.adj = adj)
    (r : Fin 4) (b : Bool) :
    ∃ w : Fin 52, w ≠ root r ∧
      (R.path (root r)).endpoint b ∈ (R.path w).piece.trace := by
  classical
  let blocked (s : Fin 4) : Bool := Classical.choose (private_occupied R shape s)
  have block_spec (s : Fin 4) : ∃ v : Fin 13, v ≠ 0 ∧
      (R.path (root s)).endpoint (blocked s) ∈ (R.path (copy s v)).piece.trace :=
    Classical.choose_spec (private_occupied R shape s)
  have exclusion (s t : Fin 4) (hne : s ≠ t) :
      (R.path (root s)).endpoint (blocked s) ∉ (R.path (root t)).piece.trace := by
    intro ht
    obtain ⟨v,hv,hmem⟩ := block_spec s
    have ha := (R.adjacency (copy s v) (root t) (private_cross_ne s t v hne)).mpr
      ⟨_,hmem,ht⟩
    rw [shape,private_no_cross s t v hne hv] at ha
    contradiction
  have edge (i : Fin 4) : R.adj (root (left i)) (root (right i)) = true := by
    rw [shape,cycle_edge]
  let C : RootContacts := {
    trace := fun s => (R.path (root s)).piece.trace
    endpoint := fun s => (R.path (root s)).endpoint
    blocked := blocked
    contact := fun i => R.contact (root (left i)) (root (right i))
    on_left := fun i => (R.contact_mem (edge i)).1
    on_right := fun i => (R.contact_mem (edge i)).2
    meeting_adj := by
      intro s t p hne hs ht
      have neq : root s ≠ root t := fun he => hne (root_injective he)
      have ha := (R.adjacency (root s) (root t) neq).mpr ⟨p,hs,ht⟩
      simpa [shape,root_shape] using ha
    cover := fun i => R.touch_only _ _ (R.edge_ne (edge i)) _
      (R.contact_mem (edge i)).1 (R.contact_mem (edge i)).2
    blocked_exclusion := exclusion }
  by_cases hb : b = blocked r
  · obtain ⟨v,hv,hmem⟩ := block_spec r
    refine ⟨copy r v,?_,?_⟩
    · exact fun he => hv (copy_injective r he)
    · simpa [hb] using hmem
  · obtain ⟨i,hi⟩ := C.all_available_endpoints_used r b hb
    have hl := C.on_left i
    have hr := C.on_right i
    rw [hi] at hl hr
    by_cases he : left i = r
    · refine ⟨root (right i),?_,hr⟩
      intro neq
      have same : right i = r := root_injective neq
      exact edge_distinct i (he.trans same.symm)
    · exact ⟨root (left i), fun neq => he (root_injective neq),hl⟩

#print axioms private_occupied
#print axioms all_root_endpoints_occupied

end CPGGadget
