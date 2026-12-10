import SourceLocalCharts
import SourceAssembledEdges
import FiniteLabelEdges

/-! The actual family-certificate edge relation is exactly the original
I.adj restricted to vertices outside connector positions 2/3/4. -/

set_option autoImplicit false

namespace CPGSourcePatchEdgeShape
open Complexity Complexity.SAT Complexity.Planar CPGBookSource CPGPlanarNodeOrbits
open CPGSourcePortFamily CPGSourcePatchLabels CPGSourceLocalCharts
open CPGSourcePatchCertificates CPGMultiportOwnedState CPGCorePortPatches
open CPGCorePortPatchShape CPGFormulaClausePorts

def DartEdge {U V : Type} {r : Nat} {owner : V → U} {v : U} {O : Equiv.Perm (Fin r)}
    (D : Certificate owner v O) (a b : V) : Prop :=
  ∃ d : Fin D.n, D.label d=a ∧ D.label (D.map.edge d)=b

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P C : Equiv.Perm (Fin (occurrenceCount f)))
  (hc : ∀ x y, Orbit C x y ↔ F.satInput.source.clause x=F.satInput.source.clause y)

theorem positive_edges (o : Fin (occurrenceCount f)) (hs : F.satInput.source.positive o=true)
    (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (positive F P C hc o) a b ↔ EdgeAt F P (.inl o) a b := by
  have hlocal : localAdj F (.inl o)=variableAdj positiveSlots := by
    simp only [localAdj,hs,ite_true]
    rfl
  simp only [EdgeAt,hlocal]
  exact CPGFiniteLabelEdges.edge_iff (e := 17) VariablePositive.map VariablePositive.edge_pairing VariablePositive.EN
    (variableAdj positiveSlots) positive_shape (label F P (.inl o)) a b

theorem negative_edges (o : Fin (occurrenceCount f)) (hs : F.satInput.source.positive o=false)
    (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (negative F P C hc o) a b ↔ EdgeAt F P (.inl o) a b := by
  have hlocal : localAdj F (.inl o)=variableAdj negativeSlots := by
    simp only [localAdj,hs,Bool.false_eq_true,ite_false]
    rfl
  simp only [EdgeAt,hlocal]
  exact CPGFiniteLabelEdges.edge_iff (e := 17) VariableNegative.map VariableNegative.edge_pairing VariableNegative.EN
    (variableAdj negativeSlots) negative_shape (label F P (.inl o)) a b

theorem implication_edges (o : Fin (occurrenceCount f)) (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (implication F P C hc o) a b ↔ EdgeAt F P (.inr (.inr o)) a b :=
  CPGFiniteLabelEdges.edge_iff (e := 17) ClauseTwo.map ClauseTwo.edge_pairing ClauseTwo.EN
    (clauseAdjacency (r := 2)) clause_two_shape (label F P (.inr (.inr o))) a b

def SizedEdge {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (a b : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ x y : Fin (10+r), clauseAdjacency x y=true ∧ sizedLabel F P j hr x=a ∧ sizedLabel F P j hr y=b

theorem binary_edges (j : Fin f.length) (hr : f[j].length=2)
    (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (binary F P C hc j hr) a b ↔ SizedEdge F P j hr a b :=
  CPGFiniteLabelEdges.edge_iff (e := 17) ClauseTwo.map ClauseTwo.edge_pairing ClauseTwo.EN
    (clauseAdjacency (r := 2)) clause_two_shape (sizedLabel F P j hr) a b

theorem ternary_edges (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThree.order)
    (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (ternary F P C hc j hr ho) a b ↔ SizedEdge F P j hr a b :=
  CPGFiniteLabelEdges.edge_iff (e := 18) ClauseThree.map ClauseThree.edge_pairing ClauseThree.EN
    (clauseAdjacency (r := 3)) clause_three_shape (sizedLabel F P j hr) a b

theorem reverse_edges (j : Fin f.length) (hr : f[j].length=3)
    (ho : (portsOfSize F C hc j hr P).order=ClauseThreeReverse.order)
    (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (ternaryReverse F P C hc j hr ho) a b ↔ SizedEdge F P j hr a b :=
  CPGFiniteLabelEdges.edge_iff (e := 18) ClauseThreeReverse.map ClauseThreeReverse.edge_pairing ClauseThreeReverse.EN
    (clauseAdjacency (r := 3)) clause_reverse_shape (sizedLabel F P j hr) a b

theorem ofSized_edges {r : Nat} (j : Fin f.length) (hr : f[j].length=r)
    (D : Certificate (CPGSourcePatchLabels.owner F P) (Sum.inr (Sum.inl j))
      (portsOfSize F C hc j hr P).order) (a b : (F.satInput.normalized P).Vertex)
    (he : DartEdge D a b ↔ SizedEdge F P j hr a b) :
    DartEdge (ofSized F P C hc j hr D) a b ↔ EdgeAt F P (.inr (.inl j)) a b := by
  subst r
  exact he

theorem original_edges (j : Fin f.length) (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (original F P C hc j) a b ↔ EdgeAt F P (.inr (.inl j)) a b := by
  classical
  by_cases h2 : f[j].length=2
  · have he : original F P C hc j=ofSized F P C hc j h2 (binary F P C hc j h2) := by
      unfold original
      exact dif_pos h2
    rw [he]
    exact ofSized_edges F P C hc j h2 _ a b (binary_edges F P C hc j h2 a b)
  · have h3 : f[j].length=3 := (F.clause_size j).resolve_left h2
    by_cases ho : (portsOfSize F C hc j h3 P).order=ClauseThree.order
    · have he : original F P C hc j=ofSized F P C hc j h3 (ternary F P C hc j h3 ho) := by
        unfold original
        rw [dif_neg h2,dif_pos ho]
      rw [he]
      exact ofSized_edges F P C hc j h3 _ a b (ternary_edges F P C hc j h3 ho a b)
    · have he : original F P C hc j=ofSized F P C hc j h3
          (ternaryReverse F P C hc j h3 ((order_three F C hc j h3 P).resolve_left ho)) := by
        unfold original
        rw [dif_neg h2,dif_neg ho]
      rw [he]
      exact ofSized_edges F P C hc j h3 _ a b
        (reverse_edges F P C hc j h3 ((order_three F C hc j h3 P).resolve_left ho) a b)

theorem family_edges (v : Node f) (a b : (F.satInput.normalized P).Vertex) :
    DartEdge (family F P C hc v) a b ↔ EdgeAt F P v a b := by
  rcases v with o|j|o
  · cases hs : F.satInput.source.positive o
    · have he : family F P C hc (.inl o)=negative F P C hc o := by simp [family,hs]
      rw [he]
      exact negative_edges F P C hc o hs a b
    · have he : family F P C hc (.inl o)=positive F P C hc o := by simp [family,hs]
      rw [he]
      exact positive_edges F P C hc o hs a b
  · exact original_edges F P C hc j a b
  · exact implication_edges F P C hc o a b

theorem patch_edges_iff (a b : (F.satInput.normalized P).Vertex) :
    CPGSourceAssembledEdges.PatchEdge F P C hc a b ↔
    CPGCorePatchCoverage.Active (F.satInput.normalized P) a ∧
    CPGCorePatchCoverage.Active (F.satInput.normalized P) b ∧ (F.satInput.normalized P).adj a b=true := by
  change (∃ v : Node f, DartEdge (family F P C hc v) a b) ↔ _
  simp_rw [family_edges]
  exact chart_edges_iff F P a b

#print axioms positive_edges
#print axioms negative_edges
#print axioms implication_edges
#print axioms binary_edges
#print axioms ternary_edges
#print axioms reverse_edges
#print axioms original_edges
#print axioms family_edges
#print axioms patch_edges_iff

end CPGSourcePatchEdgeShape
