import SourcePortFamily
import CorePatchOwners
import NormalizedOccurrenceInterfaces

/-! Every finite patch is labelled by the original SAT-core vertices. The
owner certificate proves separation of all distinct patches, not merely of
their selected interface vertices. -/

set_option autoImplicit false

namespace CPGSourcePatchLabels
open Complexity Complexity.SAT CPGBookSource CPGSourcePortFamily
open CPGNormalizedOccurrenceInterfaces

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P : Equiv.Perm (Fin (occurrenceCount f)))

def nodeEquiv (f : CNF) : Node f ≃ Fin (occurrenceCount f) ⊕ Fin (f.length+occurrenceCount f) :=
  Equiv.sumCongr (Equiv.refl _) finSumFinEquiv

def vertexCount (f : CNF) : Node f → Nat
  | .inl _ => 11
  | .inr (.inl j) => 10+f[j].length
  | .inr (.inr _) => 12

def label : (v : Node f) → Fin (vertexCount f v) → (F.satInput.normalized P).Vertex
  | .inl o => CPGCorePatchOwners.Variable.label (variableInterface F.satInput P o)
  | .inr (.inl j) => CPGCorePatchOwners.Clause.label (originalClauseInterface F P j)
  | .inr (.inr o) => CPGCorePatchOwners.Clause.label (implicationInterface F.satInput P o)

def owner (x : (F.satInput.normalized P).Vertex) : Node f :=
  (nodeEquiv f).symm (CPGCorePatchOwners.owner (F.satInput.normalized P) x)

theorem label_injective (v : Node f) : Function.Injective (label F P v) := by
  rcases v with o|j|o
  · exact CPGCorePatchOwners.Variable.label_injective _
  · exact CPGCorePatchOwners.Clause.label_injective _
  · exact CPGCorePatchOwners.Clause.label_injective _

theorem owner_label (v : Node f) (x : Fin (vertexCount f v)) : owner F P (label F P v x)=v := by
  apply (nodeEquiv f).injective
  rw [owner,Equiv.apply_symm_apply]
  rcases v with o|j|o
  · exact CPGCorePatchOwners.Variable.owner_label _ _
  · exact CPGCorePatchOwners.Clause.owner_label _ _
  · exact CPGCorePatchOwners.Clause.owner_label _ _

theorem disjoint (v w : Node f) (hne : v≠w)
    (x : Fin (vertexCount f v)) (y : Fin (vertexCount f w)) : label F P v x≠label F P w y := by
  intro h
  have hh := congrArg (owner F P) h
  rw [owner_label,owner_label] at hh
  exact hne hh

theorem family_injective : Function.Injective (fun p : (v : Node f) × Fin (vertexCount f v) =>
    label F P p.1 p.2) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  have hv : v=w := by
    have hh := congrArg (owner F P) h
    simpa only [owner_label] using hh
  subst w
  have hx := label_injective F P v h
  change x=y at hx
  subst y
  rfl

#print axioms label_injective
#print axioms owner_label
#print axioms disjoint
#print axioms family_injective

end CPGSourcePatchLabels
