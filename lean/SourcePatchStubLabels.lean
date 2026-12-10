import SourcePatchCertificates
import CorePatchLabelLayout

/-! The actual family certificates attach each source port to the unchanged
connector stub. Clause size transports preserve the original literal slot. -/

set_option autoImplicit false

namespace CPGSourcePatchStubLabels
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGMultiportOwnedState CPGCorePortPatches
open CPGSourcePatchCertificates CPGFormulaClausePorts CPGNormalizedOccurrenceInterfaces

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

def stub : (v : Node f) → Fin (arity f v) → (F.satInput.normalized P).Vertex
  | .inl o, i => (F.satInput.normalized P).connector ((variableInterface F.satInput P o).occurrence i) 1
  | .inr (.inl j), i => (F.satInput.normalized P).connector ((originalClauseInterface F P j).occurrence i) 5
  | .inr (.inr o), i => (F.satInput.normalized P).connector ((implicationInterface F.satInput P o).occurrence i) 5

theorem sized_leaf {r : Nat} (j : Fin f.length) (hr : f[j].length=r) (i : Fin r) :
    sizedLabel F P j hr ((CPGCorePatchOwners.Clause.decode r).symm (Sum.inr (Sum.inr i)))=
      (F.satInput.normalized P).connector
        (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))) 5 := by
  subst r
  change CPGCorePatchOwners.Clause.label (originalClauseInterface F P j)
    ((CPGCorePatchOwners.Clause.decode f[j].length).symm (Sum.inr (Sum.inr i)))=_
  unfold CPGCorePatchOwners.Clause.label
  rw [Equiv.apply_symm_apply]
  rfl

theorem binary_stub (j : Fin f.length) (hr : f[j].length=2) (i : Fin 2) :
    (binary F P C hc j hr).label ((binary F P C hc j hr).ports.dart i)=
      (F.satInput.normalized P).connector
        (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))) 5 := by
  change sizedLabel F P j hr (ClauseTwo.EN (ClauseTwo.ports.dart i))=_
  have he : ClauseTwo.EN (ClauseTwo.ports.dart i)=
      (CPGCorePatchOwners.Clause.decode 2).symm (Sum.inr (Sum.inr i)) := by
    apply (CPGCorePatchOwners.Clause.decode 2).injective
    rw [CPGCorePatchLabelLayout.binary_port_index,Equiv.apply_symm_apply]
  rw [he,sized_leaf]

theorem ternary_stub (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThree.order) (i : Fin 3) :
    (ternary F P C hc j hr ho).label ((ternary F P C hc j hr ho).ports.dart i)=
      (F.satInput.normalized P).connector
        (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))) 5 := by
  change sizedLabel F P j hr (ClauseThree.EN (ClauseThree.ports.dart i))=_
  have he : ClauseThree.EN (ClauseThree.ports.dart i)=
      (CPGCorePatchOwners.Clause.decode 3).symm (Sum.inr (Sum.inr i)) := by
    apply (CPGCorePatchOwners.Clause.decode 3).injective
    rw [CPGCorePatchLabelLayout.ternary_port_index,Equiv.apply_symm_apply]
  rw [he,sized_leaf]

theorem reverse_stub (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThreeReverse.order) (i : Fin 3) :
    (ternaryReverse F P C hc j hr ho).label ((ternaryReverse F P C hc j hr ho).ports.dart i)=
      (F.satInput.normalized P).connector
        (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))) 5 := by
  change sizedLabel F P j hr (ClauseThreeReverse.EN (ClauseThreeReverse.ports.dart i))=_
  have he : ClauseThreeReverse.EN (ClauseThreeReverse.ports.dart i)=
      (CPGCorePatchOwners.Clause.decode 3).symm (Sum.inr (Sum.inr i)) := by
    apply (CPGCorePatchOwners.Clause.decode 3).injective
    rw [CPGCorePatchLabelLayout.reverse_port_index,Equiv.apply_symm_apply]
  rw [he,sized_leaf]

theorem ofSized_stub {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (D : Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order)
    (hm : ∀ i, D.label (D.ports.dart i)=(F.satInput.normalized P).connector
      (finProdFinEquiv (F.clauseOccurrence j (Fin.cast hr.symm i),(0 : Fin 3))) 5) :
    ∀ i : Fin f[j].length,
      (ofSized F P C hc j hr D).label ((ofSized F P C hc j hr D).ports.dart i)=
        stub F P (.inr (.inl j)) i := by
  subst r
  exact hm

theorem original_stub (j : Fin f.length) (i : Fin f[j].length) :
    (original F P C hc j).label ((original F P C hc j).ports.dart i)=
      stub F P (.inr (.inl j)) i := by
  classical
  by_cases h2 : f[j].length=2
  · have he : original F P C hc j=ofSized F P C hc j h2 (binary F P C hc j h2) := by
      unfold original
      exact dif_pos h2
    rw [he]
    exact ofSized_stub F P C hc j h2 _ (binary_stub F P C hc j h2) i
  · have h3 : f[j].length=3 := (F.clause_size j).resolve_left h2
    by_cases ho : (portsOfSize F C hc j h3 P).order=ClauseThree.order
    · have he : original F P C hc j=ofSized F P C hc j h3 (ternary F P C hc j h3 ho) := by
        unfold original
        rw [dif_neg h2,dif_pos ho]
      rw [he]
      exact ofSized_stub F P C hc j h3 _ (ternary_stub F P C hc j h3 ho) i
    · have he : original F P C hc j=ofSized F P C hc j h3
          (ternaryReverse F P C hc j h3 ((order_three F C hc j h3 P).resolve_left ho)) := by
        unfold original
        rw [dif_neg h2,dif_neg ho]
      rw [he]
      exact ofSized_stub F P C hc j h3 _
        (reverse_stub F P C hc j h3 ((order_three F C hc j h3 P).resolve_left ho)) i

theorem family_stub (v : Node f) (i : Fin (arity f v)) :
    (family F P C hc v).label ((family F P C hc v).ports.dart i)=stub F P v i := by
  rcases v with o|j|o
  · change Fin 3 at i
    cases hs : F.satInput.source.positive o
    · have he : family F P C hc (.inl o)=negative F P C hc o := by simp [family,hs]
      rw [he]
      exact CPGCorePatchLabelLayout.negative_port_label (variableInterface F.satInput P o) i
    · have he : family F P C hc (.inl o)=positive F P C hc o := by simp [family,hs]
      rw [he]
      exact CPGCorePatchLabelLayout.positive_port_label (variableInterface F.satInput P o) i
  · exact original_stub F P C hc j i
  · exact CPGCorePatchLabelLayout.binary_port_label (implicationInterface F.satInput P o) i

#print axioms sized_leaf
#print axioms binary_stub
#print axioms ternary_stub
#print axioms reverse_stub
#print axioms original_stub
#print axioms family_stub

end CPGSourcePatchStubLabels
