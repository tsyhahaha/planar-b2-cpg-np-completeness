import BookCoreEmbeddingInjective
import SATPositiveAttachment

/-! The actual source-vertex embedding carries every required attachment to
a proved globally free short path. All geometric fields of CoreCertificate
are supplied here; the exact SAT adjacency equation remains an explicit
premise of coreCertificateOfShape, not an asserted result. -/

set_option autoImplicit false

namespace CPGBookOccurrenceLayout.Input
open CPGCoordinateCertificate CPGCoreVertexRelabel CPGScaledFreeWindow

variable {nv nc no : Nat}

theorem coreEmbedding_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : (S.normalized M).Vertex) (hx : (S.normalized M).needsFree x = true) :
    S.CorePathFree M a ha (S.coreEmbedding M a ha x) := by
  rcases x with ⟨v,w⟩|⟨c,w⟩|⟨r,j⟩|d
  · have hw : w.val < 4 := by simpa only [CPGSATCore.Instance.needsFree,decide_eq_true_eq] using hx
    exact S.corePath_rim_free hm hlevels a ha v
      ⟨(wheelIndex (S.variableTemplate M a v).portMap w).val,wheelIndex_rim_lt _ w hw⟩
  · have hw : w.val < 6 := by simpa only [CPGSATCore.Instance.needsFree,decide_eq_true_eq] using hx
    exact S.corePath_clause_core_free hm hlevels a ha (finSumFinEquiv.symm c)
      ⟨(clauseIndex (S.clauseTemplate M a ha (finSumFinEquiv.symm c)).matching w).val,
        clauseIndex_core_lt _ w hw⟩
  · have hj : 0 < j.val ∧ j.val < 6 := by
      simpa only [CPGSATCore.Instance.needsFree,decide_eq_true_eq] using hx
    have h0 : j.val ≠ 0 := by omega
    have h6 : j.val ≠ 6 := by omega
    simp only [coreEmbedding,connectorCoreLabel,dif_neg h0,dif_neg h6]
    exact S.corePath_connector_free hm hlevels a ha _ _
  · apply S.corePath_unused_port_free hm hlevels a ha (finSumFinEquiv.symm d.val.1) d.val.2
    simpa only [Equiv.apply_symm_apply] using d.property

noncomputable def coreCertificateEmbed (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) (x : (S.normalized M).Vertex) : Fin (S.coreList M a ha).length :=
  S.coreIndex M a ha (S.coreEmbedding M a ha x)

theorem coreCertificateEmbed_injective (S : Input nv nc no) (M : Int) (a : Fin no → Bool)
    (ha : S.Satisfies M a) : Function.Injective (S.coreCertificateEmbed M a ha) :=
  (S.coreIndex_injective M a ha).comp (S.coreEmbedding_injective M a ha)

def corePrevious (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : (S.normalized M).Attachment) : Point :=
  let p := S.corePath M a ha (S.coreEmbedding M a ha x.val)
  p.getD (p.length-2) (0,0)

def coreLast (S : Input nv nc no) (M : Int) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : (S.normalized M).Attachment) : Point :=
  (S.corePath M a ha (S.coreEmbedding M a ha x.val)).getLastD (0,0)

theorem coreAttachment_short (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : (S.normalized M).Attachment) :
    ShortEnd ((S.coreList M a ha).getD (S.coreCertificateEmbed M a ha x.val).val [])
      (S.corePrevious M a ha x) (S.coreLast M a ha x) := by
  simp only [coreCertificateEmbed,S.coreList_getD_index]
  exact S.corePath_shortEnd hm hlevels a ha _

theorem coreAttachment_free (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (x : (S.normalized M).Attachment) (w : Fin (S.coreList M a ha).length)
    (hne : w ≠ S.coreCertificateEmbed M a ha x.val) :
    S.coreLast M a ha x ∉ ((checkedRepresentation (S.coreList_checked hm hlevels a ha)).path w).piece.trace :=
  S.coreList_free hm hlevels a ha (S.coreEmbedding M a ha x.val)
    (S.coreEmbedding_free hm hlevels a ha x.val x.property) w hne

noncomputable def coreCertificateOfShape (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (shape : ∀ x y : (S.normalized M).Vertex,
      drawingAdj (S.coreList M a ha).length (contactEdges (S.coreList M a ha))
        (S.coreCertificateEmbed M a ha x) (S.coreCertificateEmbed M a ha y) =
        (S.normalized M).adj x y) : CPGSATCore.CoreCertificate (S.normalized M) where
  paths := S.coreList M a ha
  edges := contactEdges (S.coreList M a ha)
  valid := S.coreList_checked hm hlevels a ha
  embed := S.coreCertificateEmbed M a ha
  injective := S.coreCertificateEmbed_injective M a ha
  shape := shape
  previous := S.corePrevious M a ha
  last := S.coreLast M a ha
  short := S.coreAttachment_short hm hlevels a ha
  free := S.coreAttachment_free hm hlevels a ha

#print axioms coreEmbedding_free
#print axioms coreCertificateEmbed_injective
#print axioms coreAttachment_short
#print axioms coreAttachment_free
#print axioms coreCertificateOfShape

end CPGBookOccurrenceLayout.Input
