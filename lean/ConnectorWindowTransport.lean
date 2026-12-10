import AdjustedWindowSafety

/-! Transport the exact local trace and endpoint contract through coordinate
symmetries and translations, then apply it to the actual adjusted connector. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGConnectorChain
open CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths CPGIntegerRouteClearance

theorem Frame.near_map (F : Frame) (R : Int) (p q : Int × Int) :
    NearPoint 1 R (F.point p) (F.point q) ↔ NearPoint 1 R p q := by
  rcases F with ⟨o,nx,ny,s⟩
  cases nx <;> cases ny <;> cases s
  all_goals simp only [Frame.point,signed,Bool.false_eq_true,if_false,if_true,NearPoint,Int.one_mul]
  all_goals constructor <;> intro h <;> omega

theorem Frame.ends_map (F : Frame) (p : Path) (hp : 2 ≤ p.length ∧ p.length ≤ 4) (q : Int × Int) :
    F.point q ∈ ends (F.path p) ↔ q ∈ ends p := by
  rcases CPGRouteSubdivision.short_list_cases p hp.1 hp.2 with
    ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,d,rfl⟩
  all_goals simp [Frame.path,ends,F.injective.eq_iff]

structure WindowView (C : Data) (port : Int × Int) (index : Fin 5) (stub : Path) : Prop where
  trace : ∀ i q, NearPoint 1 41 port q →
    (Trace (C.path i) q ↔ i = index ∧ Trace stub q)
  ends : ∀ i q, NearPoint 1 41 port q →
    (q ∈ CPGCoordinateCertificate.ends (C.path i) ↔ i = index ∧ q ∈ CPGCoordinateCertificate.ends stub)
  stub_short : 2 ≤ stub.length ∧ stub.length ≤ 4

theorem WindowView.map {C : Data} {port : Int × Int} {index : Fin 5} {stub : Path}
    (h : WindowView C port index stub) (F : Frame) :
    WindowView (C.map F) (F.point port) index (F.path stub) := by
  constructor
  · intro i q hq
    obtain ⟨r,rfl⟩ := F.surjective q
    change Trace (F.path (C.path i)) (F.point r) ↔ i = index ∧ Trace (F.path stub) (F.point r)
    rw [F.trace_map,F.trace_map]
    exact h.trace i r ((F.near_map 41 port r).mp hq)
  · intro i q hq
    obtain ⟨r,rfl⟩ := F.surjective q
    change F.point r ∈ CPGCoordinateCertificate.ends (F.path (C.path i)) ↔
      i = index ∧ F.point r ∈ CPGCoordinateCertificate.ends (F.path stub)
    rw [F.ends_map (C.path i) (by simp [Data.path]),F.ends_map stub h.stub_short]
    exact h.ends i r ((F.near_map 41 port r).mp hq)
  · simpa only [Frame.path,List.length_map] using h.stub_short

end CPGConnectorChain

namespace CPGCanonicalConnector.Shape
open CPGConnectorChain

theorem start_view (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe) (rev : Bool) :
    WindowView (s.chain rev) (0,0) (if rev then 4 else 0) (s.startStub rev) :=
  ⟨s.start_window hs rev,s.start_ends_window hs rev,by cases rev <;> simp [startStub]⟩

theorem finish_view (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe) (rev : Bool) :
    WindowView (s.chain rev) s.finish (if rev then 0 else 4) (s.finishStub rev) :=
  ⟨s.finish_window hs rev,s.finish_ends_window hs rev,by cases rev <;> simp [finishStub]⟩

end CPGCanonicalConnector.Shape

namespace CPGRoutePerturbation.Form
open CPGConnectorChain CPGCoordinateCertificate CPGIntegerRouteClearance

def startStub (f : Form) (rev : Bool) : Path := f.normalFrame.path (f.normalShape.startStub rev)
def finishStub (f : Form) (rev : Bool) : Path := f.normalFrame.path (f.normalShape.finishStub rev)

theorem normalFrame_start (f : Form) : f.normalFrame.point (0,0) = f.start := by
  cases f <;> simp [normalFrame,Frame.point,signed,start]

theorem normalFrame_finish (f : Form) : f.normalFrame.point f.normalShape.finish = f.finish := by
  cases f <;> simp [normalFrame,normalShape,Frame.point,signed,finish,CPGCanonicalConnector.Shape.finish]
  all_goals try split_ifs
  all_goals try simp only [abs_formula]
  all_goals try split_ifs
  all_goals simp_all
  all_goals omega

theorem start_view (f : Form) (hs : f.normalShape.WindowSafe) (rev : Bool) :
    WindowView (f.connector rev) f.start (if rev then 4 else 0) (f.startStub rev) := by
  have h := (f.normalShape.start_view hs rev).map f.normalFrame
  simpa only [connector,startStub,f.normalFrame_start] using h

theorem finish_view (f : Form) (hs : f.normalShape.WindowSafe) (rev : Bool) :
    WindowView (f.connector rev) f.finish (if rev then 0 else 4) (f.finishStub rev) := by
  have h := (f.normalShape.finish_view hs rev).map f.normalFrame
  simpa only [connector,finishStub,f.normalFrame_finish] using h

end CPGRoutePerturbation.Form

namespace CPGRoutePerturbation.OrientedForm
open CPGConnectorChain CPGCoordinateCertificate CPGIntegerRouteClearance

def startStub (f : OrientedForm) (K : Int) (a b : Int × Int) (rev : Bool) : Path :=
  (swapFrame f.vertical).path ((f.connectorForm K a b).startStub rev)

def finishStub (f : OrientedForm) (K : Int) (a b : Int × Int) (rev : Bool) : Path :=
  (swapFrame f.vertical).path ((f.connectorForm K a b).finishStub rev)

theorem connector_start_view (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (rev : Bool) :
    WindowView (f.connector K a b rev) a (if rev then 4 else 0) (f.startStub K a b rev) := by
  have hs := f.form.adjusted_window_safe hf hR hK _ _ (f.near_start a ha) (f.near_finish b hb)
  have h := ((f.connectorForm K a b).start_view hs rev).map (swapFrame f.vertical)
  have he : (swapFrame f.vertical).point (f.connectorForm K a b).start = a := by
    rw [connectorForm,(f.form.adjustedForm_endpoints K _ _).1,swapFrame_point,flipPoint_twice]
  simpa only [connector,startStub,he] using h

theorem connector_finish_view (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2002 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (rev : Bool) :
    WindowView (f.connector K a b rev) b (if rev then 0 else 4) (f.finishStub K a b rev) := by
  have hs := f.form.adjusted_window_safe hf hR hK _ _ (f.near_start a ha) (f.near_finish b hb)
  have h := ((f.connectorForm K a b).finish_view hs rev).map (swapFrame f.vertical)
  have he : (swapFrame f.vertical).point (f.connectorForm K a b).finish = b := by
    rw [connectorForm,(f.form.adjustedForm_endpoints K _ _).2,swapFrame_point,flipPoint_twice]
  simpa only [connector,finishStub,he] using h

#print axioms CPGConnectorChain.Frame.near_map
#print axioms CPGConnectorChain.Frame.ends_map
#print axioms CPGConnectorChain.WindowView.map
#print axioms connector_start_view
#print axioms connector_finish_view

end CPGRoutePerturbation.OrientedForm
