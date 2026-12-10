import AttachmentFamilyShape
import DrawingSoundness

/-! Reuse the checked F52 adjacency theorem for the undirected edge-list
semantics needed by the full-graph planarity construction. -/

set_option autoImplicit false

namespace CPGGadgetEdgeListShape
open CPGCoordinateCertificate CPGAttachmentFamilyShape

theorem canonical_edge (u v : Nat) : Edge gadgetEdges u v ↔
    u ≠ v ∧ (min u v,max u v) ∈ gadgetEdges := by
  constructor
  · rintro (h|h)
    · have hb := (gadget_bounds (u,v) h).1
      exact ⟨by omega,by simpa [min_eq_left (by omega : u ≤ v),max_eq_right (by omega : u ≤ v)] using h⟩
    · have hb := (gadget_bounds (v,u) h).1
      exact ⟨by omega,by simpa [min_eq_right (by omega : v ≤ u),max_eq_left (by omega : v ≤ u)] using h⟩
  · rintro ⟨_,h⟩
    rcases Nat.le_total u v with hle|hle
    · exact Or.inl (by simpa [min_eq_left hle,max_eq_right hle] using h)
    · exact Or.inr (by simpa [min_eq_right hle,max_eq_left hle] using h)

theorem gadget_edge_iff (v w : Fin 52) : Edge gadgetEdges v.val w.val ↔ CPGGadget.adj v w = true := by
  rw [←congrFun (congrFun gadget_graph_shape v) w,canonical_edge]
  by_cases h : v = w
  · subst w
    simp [drawingAdj]
  · have hv : v.val ≠ w.val := fun he => h (Fin.ext he)
    simp [drawingAdj,h,hv]

#print axioms canonical_edge
#print axioms gadget_edge_iff

end CPGGadgetEdgeListShape
