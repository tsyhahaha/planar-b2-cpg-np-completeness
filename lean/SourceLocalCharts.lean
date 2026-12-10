import SourcePatchLabels
import CorePatchAdjacency
import CorePatchCoverage

/-! Actual finite charts cover exactly the original vertices outside the
three connector subdivision positions. Their adjacency equals the unchanged
I.adj, and every active I.adj edge lies in one chart. -/

set_option autoImplicit false

namespace CPGSourceLocalCharts
open Complexity Complexity.SAT CPGBookSource CPGSourcePortFamily CPGSourcePatchLabels
open CPGNormalizedOccurrenceInterfaces CPGCorePortPatchShape

variable {K : Nat} {f : CNF} (F : Formula K f)
  (P : Equiv.Perm (Fin (occurrenceCount f)))

def localAdj : (v : Node f) → Fin (vertexCount f v) → Fin (vertexCount f v) → Bool
  | .inl o => variableAdj (if F.satInput.source.positive o then positiveSlots else negativeSlots)
  | .inr (.inl j) => clauseAdjacency (r := f[j].length)
  | .inr (.inr _) => clauseAdjacency (r := 2)

theorem label_adj (v : Node f) (x y : Fin (vertexCount f v)) :
    (F.satInput.normalized P).adj (label F P v x) (label F P v y)=localAdj F v x y := by
  rcases v with o|j|o
  · exact CPGCorePatchAdjacency.variable_adj (variableInterface F.satInput P o) x y
  · exact CPGCorePatchAdjacency.clause_adj (originalClauseInterface F P j) (F.clause_size j) x y
  · exact CPGCorePatchAdjacency.binary_adj (implicationInterface F.satInput P o) x y

theorem label_active (v : Node f) (x : Fin (vertexCount f v)) :
    CPGCorePatchCoverage.Active (F.satInput.normalized P) (label F P v x) := by
  rcases v with o|j|o
  · exact CPGCorePatchCoverage.Variable.label_active (variableInterface F.satInput P o) x
  · exact CPGCorePatchCoverage.Clause.label_active (originalClauseInterface F P j) x
  · exact CPGCorePatchCoverage.Clause.label_active (implicationInterface F.satInput P o) x

theorem covers_owner (v : Node f) (x : (F.satInput.normalized P).Vertex)
    (ho : owner F P x=v) (hx : CPGCorePatchCoverage.Active (F.satInput.normalized P) x) :
    ∃ a : Fin (vertexCount f v), label F P v a=x := by
  have hh := congrArg (nodeEquiv f) ho
  rw [owner,Equiv.apply_symm_apply] at hh
  rcases v with o|j|o
  · exact CPGCorePatchCoverage.Variable.covers_owner (variableInterface F.satInput P o) x hh
  · exact CPGCorePatchCoverage.Clause.covers_owner (originalClauseInterface F P j) x hh hx
  · exact CPGCorePatchCoverage.Clause.covers_owner (implicationInterface F.satInput P o) x hh hx

theorem adjacent_owner (a b : (F.satInput.normalized P).Vertex)
    (ha : CPGCorePatchCoverage.Active (F.satInput.normalized P) a)
    (hb : CPGCorePatchCoverage.Active (F.satInput.normalized P) b)
    (he : (F.satInput.normalized P).adj a b=true) : owner F P a=owner F P b :=
  congrArg (nodeEquiv f).symm (CPGCorePatchCoverage.adjacent_owner (F.satInput.normalized P) a b ha hb he)

def EdgeAt (v : Node f) (a b : (F.satInput.normalized P).Vertex) : Prop :=
  ∃ x y : Fin (vertexCount f v), localAdj F v x y=true ∧ label F P v x=a ∧ label F P v y=b

theorem chart_edges_iff (a b : (F.satInput.normalized P).Vertex) :
    (∃ v : Node f, EdgeAt F P v a b) ↔
    CPGCorePatchCoverage.Active (F.satInput.normalized P) a ∧
    CPGCorePatchCoverage.Active (F.satInput.normalized P) b ∧ (F.satInput.normalized P).adj a b=true := by
  constructor
  · rintro ⟨v,x,y,he,rfl,rfl⟩
    exact ⟨label_active F P v x,label_active F P v y,by rw [label_adj]; exact he⟩
  · rintro ⟨ha,hb,he⟩
    let v := owner F P a
    obtain ⟨x,hx⟩ := covers_owner F P v a rfl ha
    obtain ⟨y,hy⟩ := covers_owner F P v b (adjacent_owner F P a b ha hb he).symm hb
    refine ⟨v,x,y,?_,hx,hy⟩
    rw [← label_adj,hx,hy]
    exact he

#print axioms label_adj
#print axioms label_active
#print axioms covers_owner
#print axioms adjacent_owner
#print axioms chart_edges_iff

end CPGSourceLocalCharts
