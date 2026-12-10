import SourcePatchLabels
import MultiportOwnedState

/-! The actual normalized source, including its exact port order and vertex
partition, initializes the family invariant. No satisfiability assumption is
used here. -/

set_option autoImplicit false

namespace CPGSourceInitialState
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGNormalizedIncidenceRotation

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

noncomputable def order (v : Node f) : Equiv.Perm (Fin (arity f v)) :=
  (ports F P C hc v).order

noncomputable def initial (hg : (expandedMap P C).Planar) :
    State (arity f) (CPGSourcePatchLabels.owner F P) (order F P C hc) ∅ where
  n := occurrenceCount f*6
  e := occurrenceCount f*3
  even := by omega
  map := expandedMap P C
  pairing := expanded_edge_pairing P C
  planar := hg
  ends x := Sum.inl (endNode F P x)
  orbit := by
    intro x y
    simpa only [Sum.inl.injEq] using node_orbit F P C hc x y
  ports v _ := ports F P C hc v
  port_order _ _ := rfl
  left_fresh := by intros; simp
  port_spec := by
    intro v _ x
    simp only [Sum.inl.injEq]
    constructor
    · intro h
      obtain ⟨w,i,hi⟩ := covers F P C hc x
      have hw : w=v := by
        have hh := port_end F P C hc w i
        rw [hi,h] at hh
        exact hh.symm
      subst w
      exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩
      exact port_end F P C hc v i
  right_owned := by intros; contradiction

#print axioms initial

end CPGSourceInitialState
