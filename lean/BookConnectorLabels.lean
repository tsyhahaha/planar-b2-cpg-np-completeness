import BookConnectorChains
import ConnectorLabels

/-! Same-chain contacts agree with the exact original normalized SAT graph,
including connectors whose chosen geometric traversal is reversed. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGConnectorChain CPGVariableCyclePaths

variable {nv nc no : Nat}

theorem connector_internal_shape (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) (i j : Fin 5) (hne : i ≠ j) :
    (∃ q, Trace ((S.connectorChain M a ha e).path i) q ∧ Trace ((S.connectorChain M a ha e).path j) q) ↔
      (S.normalized M).adj
        ((S.normalized M).connector (Incidence.index e) (internal (S.connectorReverse M a e) i))
        ((S.normalized M).connector (Incidence.index e) (internal (S.connectorReverse M a e) j)) = true := by
  rw [(S.normalized M).connector_shape]
  exact (S.connectorChain M a ha e).contact_adjacency (S.connectorChain_valid hm hlevels a ha e) _ i j hne

#print axioms connector_internal_shape

end CPGBookOccurrenceLayout.Input
