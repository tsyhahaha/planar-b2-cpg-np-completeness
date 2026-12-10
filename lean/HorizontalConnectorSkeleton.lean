import HorizontalConnectorNormalization
import ConnectorSkeleton

/-! The normalized internal connector uses the actual six subdivision
vertices. Every internal path lies within one unit of the original route. -/

set_option autoImplicit false

namespace CPGRoutePerturbation.Form
open CPGCoordinateCertificate CPGVariableCyclePaths CPGCoreTemplatePorts CPGIntegerRouteClearance
open CPGConnectorChain CPGRouteSubdivision

theorem normal_outward (f : Form) (hf : f.Valid) :
    outward f.normalDirection f.start (f.points.getD 1 (0,0)) := by
  cases f <;> simp only [Valid] at hf
  all_goals simp only [normalDirection]
  all_goals split_ifs
  all_goals simp [points,start,straight,elbow,around,outward]; omega

theorem connector_node (f : Form) (rev : Bool) (i : Fin 6) :
    (f.connector rev).node i = orderedNode (five f.points f.normalDirection) rev i := by
  have hlen : f.normalShape.points.length = 6 := by cases f <;> rfl
  have hi : (if rev then 5-i.val else i.val) < f.normalShape.points.length := by
    rw [hlen]
    cases rev <;> simp; omega
  have h := congrArg (fun p : Path => p.getD (if rev then 5-i.val else i.val) (0,0)) f.normal_points
  rw [Frame.getD_path _ _ _ hi] at h
  exact h

theorem connector_endpoints (f : Form) (rev : Bool) :
    (f.connector rev).node 0 = (if rev then f.finish else f.start) ∧
    (f.connector rev).node 5 = (if rev then f.start else f.finish) := by
  rw [f.connector_node,f.connector_node]
  cases f <;> cases rev <;> simp [orderedNode,five,points,straight,elbow,around,start,finish]

theorem connector_neighborhood (f : Form) (hf : f.Valid) (hgap : 1000 ≤ |f.firstX-f.start.1|)
    (rev : Bool) (i : Fin 5) (q : Int × Int) (hq : Trace ((f.connector rev).path i) q) :
    ∃ p, Trace f.points p ∧ NearPoint 1 1 p q := by
  obtain ⟨p,hp,hpq⟩ := (f.connector rev).trace_neighborhood (f.connector_valid hf hgap rev) i q hq
  have hlo : 2 ≤ f.points.length := by cases f <;> simp [points,straight,elbow,around]
  have hhi : f.points.length ≤ 4 := by cases f <;> simp [points,straight,elbow,around]
  have hlen := (five_endpoints f.points f.normalDirection hlo hhi).1
  have hsk := (f.connector rev).skeleton_of_nodes _ hlen rev (f.connector_node rev) p hp
  refine ⟨p,five_trace_subset f.points f.normalDirection hlo hhi ?_ ?_ p hsk,hpq⟩
  · simpa only [(f.endpoints).1] using f.normal_outward hf
  · cases f <;> simpa [distance,points,firstX,start,straight,elbow,around] using hgap

#print axioms connector_node
#print axioms connector_endpoints
#print axioms connector_neighborhood

end CPGRoutePerturbation.Form
