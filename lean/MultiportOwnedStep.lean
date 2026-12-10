import MultiportOwnedState

/-! One replacement preserves the fixed-label family invariant. The freshness
premise of the common-endpoint theorem is discharged by ownership, and all
remaining node orders are preserved rather than re-chosen. -/

set_option autoImplicit false

namespace CPGMultiportOwnedState.Step
open Complexity Complexity.Planar CPGPlanarNodeOrbits CPGPlanarMapTransfer
open CPGMultiportBoundary CPGMultiportFaces CPGMultiportSplice
open CPGMultiportCommonEnds CPGMultiportRemainingPorts

variable {U V : Type} [DecidableEq U]
  {arity : U → Nat} {owner : V → U} {order : (v : U) → Equiv.Perm (Fin (arity v))}
  {done : Finset U} (S : State arity owner order done)
  (v : U) (hv : v∉done) (D : Patch arity owner order v)

theorem not_insert_iff {w v : U} {d : Finset U} :
    w∉insert v d ↔ w≠v ∧ w∉d := by simp only [Finset.mem_insert,not_or]

def map : Hypermap (S.n+D.n) := splice S.map D.map (S.ports v hv) D.ports
  (graphEdge_involutive S.pairing) (graphEdge_involutive D.pairing)

def ends : Fin (S.n+D.n) → U ⊕ V :=
  CPGMultiportCommonEnds.ends S.map D.map (S.ports v hv) D.ports S.ends (fun x => .inr (D.label x))

def remaining (w : U) (hw : w∉insert v done) : NodePorts (map S v hv D) (arity w) :=
  preserved S.map D.map (S.ports v hv) D.ports
    (S.ports w (not_insert_iff.mp hw).2)
    (graphEdge_involutive S.pairing) (graphEdge_involutive D.pairing)
    (S.disjoint v w hv (not_insert_iff.mp hw).2 (not_insert_iff.mp hw).1.symm)

theorem remaining_order (w : U) (hw : w∉insert v done) :
    (remaining S v hv D w hw).order=order w := S.port_order w _

theorem remaining_spec (w : U) (hw : w∉insert v done) (x : Fin (S.n+D.n)) :
    ends S v hv D x=Sum.inl w ↔ ∃ i, (remaining S v hv D w hw).dart i=x := by
  induction x using Fin.addCases with
  | left x =>
    cases hx : (S.ports v hv).index x with
    | none =>
      simp only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds,hx]
      rw [S.port_spec w (not_insert_iff.mp hw).2]
      simp only [remaining,preserved_dart,Fin.castAdd_inj]
    | some i =>
      simp only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds,hx,
        Sum.inr_ne_inl,false_iff]
      rintro ⟨j,hj⟩
      have hj' : (S.ports w (not_insert_iff.mp hw).2).dart j=x := by
        exact Fin.castAdd_inj.mp hj
      exact S.disjoint v w hv (not_insert_iff.mp hw).2
        (not_insert_iff.mp hw).1.symm i j
        (((S.ports v hv).toPorts.dart_of_index hx).trans hj'.symm)
  | right x =>
    simp only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_right,Sum.inr_ne_inl,false_iff]
    rintro ⟨i,hi⟩
    have hh := congrArg Fin.val hi
    change ((S.ports w (not_insert_iff.mp hw).2).dart i).val=S.n+x.val at hh
    have hb := ((S.ports w (not_insert_iff.mp hw).2).dart i).isLt
    omega

theorem left_fresh (x : Fin (S.n+D.n)) (w : U) (h : ends S v hv D x=Sum.inl w) :
    w∉insert v done := by
  induction x using Fin.addCases with
  | left x =>
    cases hx : (S.ports v hv).index x with
    | none =>
      simp only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds,hx] at h
      refine not_insert_iff.mpr ⟨?_,S.left_fresh x w h⟩
      intro hw
      subst w
      obtain ⟨i,hi⟩ := (S.port_spec v hv x).mp h
      have hs := (S.ports v hv).toPorts.index_dart i
      rw [hi,hx] at hs
      cases hs
    | some i => simp [ends,CPGMultiportCommonEnds.ends,oldEnds,hx] at h
  | right x => simp [ends,CPGMultiportCommonEnds.ends] at h

theorem right_owned (x : Fin (S.n+D.n)) (a : V) (h : ends S v hv D x=Sum.inr a) :
    owner a∈insert v done := by
  induction x using Fin.addCases with
  | left x =>
    cases hx : (S.ports v hv).index x with
    | none =>
      have hs : S.ends x=Sum.inr a := by
        simpa only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds,hx] using h
      exact Finset.mem_insert_of_mem (S.right_owned x a hs)
    | some i =>
      have hs : D.label (D.ports.dart i)=a := by
        simpa only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_left,oldEnds,hx,Sum.inr.injEq] using h
      rw [← hs,D.owned]
      exact Finset.mem_insert_self _ _
  | right x =>
    have hs : D.label x=a := by
      simpa only [ends,CPGMultiportCommonEnds.ends,Fin.addCases_right,Sum.inr.injEq] using h
    rw [← hs,D.owned]
    exact Finset.mem_insert_self _ _

omit [DecidableEq U] in
theorem orbit (x y : Fin (S.n+D.n)) :
    Orbit (map S v hv D).node x y ↔ ends S v hv D x=ends S v hv D y := by
  apply CPGMultiportCommonEnds.node_orbit_iff S.map D.map (S.ports v hv) D.ports
    (graphEdge_involutive S.pairing) (graphEdge_involutive D.pairing)
    S.ends (fun x => Sum.inr (D.label x)) S.orbit
  · intro a b
    simpa only [Sum.inr.injEq] using D.orbit a b
  · intro a b _
    exact S.patch_fresh v hv D a b

theorem pairing_sized {n m e q r : Nat} (G : Hypermap n) (Q : Hypermap m)
    (hn : n=2*e) (hm : m=2*q) (A : NodePorts G r) (B : LeafPorts Q r)
    (hG : IsGraphEdge G.edge) (hQ : IsGraphEdge Q.edge) :
    IsGraphEdge (splice G Q A B (graphEdge_involutive hG) (graphEdge_involutive hQ)).edge := by
  subst n
  subst m
  exact CPGMultiportPlanarity.edge_pairing G Q A B _ _ hG hQ

omit [DecidableEq U] in
theorem planar : (map S v hv D).Planar := by
  apply CPGCorePortReplacement.planar_sized S.map D.map S.even D.even (S.ports v hv) D.ports
    (graphEdge_involutive S.pairing) (graphEdge_involutive D.pairing) S.pairing D.pairing
  · intro x
    exact D.connected x _
  · rw [S.port_order]
    exact D.route
  · exact D.budget
  · exact S.planar

def step : State arity owner order (insert v done) where
  n := S.n+D.n
  e := S.e+D.e
  even := by rw [S.even,D.even]; omega
  map := map S v hv D
  pairing := pairing_sized S.map D.map S.even D.even (S.ports v hv) D.ports S.pairing D.pairing
  planar := planar S v hv D
  ends := ends S v hv D
  orbit := orbit S v hv D
  ports := remaining S v hv D
  port_order := remaining_order S v hv D
  left_fresh := left_fresh S v hv D
  port_spec := remaining_spec S v hv D
  right_owned := right_owned S v hv D

#print axioms remaining_spec
#print axioms left_fresh
#print axioms right_owned
#print axioms orbit
#print axioms planar
#print axioms step

end CPGMultiportOwnedState.Step
