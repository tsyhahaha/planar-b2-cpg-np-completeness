import CanonicalConnector

/-! Exact near-end traces of canonical connector chains. A short middle
segment is allowed for an outward Z shape; returning routes require a large
vertical separation. Both traversal directions use the same fixed graph. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace CPGCanonicalConnector.Shape
open CPGCoordinateCertificate CPGConnectorChain CPGVariableCyclePaths CPGIntegerRouteClearance

def WindowSafe : CPGCanonicalConnector.Shape → Prop
  | .line L => 1000 ≤ L
  | .corner L H => 1000 ≤ L ∧ 1000 ≤ H
  | .detour L H T => 1000 ≤ L ∧ 0 < H ∧
      (T+1000 ≤ L ∨ L+1000 ≤ T) ∧ (1000 ≤ H ∨ L < T)

def finish : CPGCanonicalConnector.Shape → Int × Int
  | .line L => (L,0)
  | .corner L H => (L,H)
  | .detour _ H T => (T,H)

def finishOuter : CPGCanonicalConnector.Shape → Int × Int
  | .line L => (L-100,0)
  | .corner L H => (L,H-100)
  | .detour L H T => (if T < L then T+100 else T-100,H)

def startStub (s : CPGCanonicalConnector.Shape) (rev : Bool) : Path :=
  if rev then [(100,0),(0,0)] else [(100,0),(0,0),s.tail false 0]

def finishStub (s : CPGCanonicalConnector.Shape) (rev : Bool) : Path :=
  if rev then [s.finishOuter,s.finish,s.tail true 0] else [s.finishOuter,s.finish]

theorem trace_two (a b q : Int × Int) :
    Trace [a,b] q ↔ CPGSegmentDirections.onBox a b q := by simp [Trace,segments]

theorem start_window (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe)
    (rev : Bool) (i : Fin 5) (q : Int × Int) (hq : NearPoint 1 41 (0,0) q) :
    Trace ((s.chain rev).path i) q ↔
      (i = (if rev then 4 else 0) ∧ Trace (s.startStub rev) q) := by
  cases s <;> cases rev <;> fin_cases i
  all_goals simp only [WindowSafe] at hs
  all_goals simp only [NearPoint] at hq
  all_goals simp [chain,Data.path,tail,node,points,startStub,trace_three,trace_two,
    CPGSegmentDirections.onBox]
  all_goals try split_ifs
  all_goals omega

theorem finish_window (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe)
    (rev : Bool) (i : Fin 5) (q : Int × Int) (hq : NearPoint 1 41 s.finish q) :
    Trace ((s.chain rev).path i) q ↔
      (i = (if rev then 0 else 4) ∧ Trace (s.finishStub rev) q) := by
  cases s <;> cases rev <;> fin_cases i
  all_goals simp only [WindowSafe] at hs
  all_goals simp only [NearPoint,finish] at hq
  all_goals simp [chain,Data.path,tail,node,points,finishStub,finishOuter,finish,trace_three,trace_two,
    CPGSegmentDirections.onBox]
  all_goals try split_ifs
  all_goals omega

theorem start_ends_window (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe)
    (rev : Bool) (i : Fin 5) (q : Int × Int) (hq : NearPoint 1 41 (0,0) q) :
    q ∈ ends ((s.chain rev).path i) ↔
      (i = (if rev then 4 else 0) ∧ q ∈ ends (s.startStub rev)) := by
  cases s <;> cases rev <;> fin_cases i
  all_goals simp only [WindowSafe] at hs
  all_goals simp only [NearPoint] at hq
  all_goals simp [chain,Data.path,tail,node,points,startStub,ends,Prod.ext_iff]
  all_goals try split_ifs
  all_goals omega

theorem finish_ends_window (s : CPGCanonicalConnector.Shape) (hs : s.WindowSafe)
    (rev : Bool) (i : Fin 5) (q : Int × Int) (hq : NearPoint 1 41 s.finish q) :
    q ∈ ends ((s.chain rev).path i) ↔
      (i = (if rev then 0 else 4) ∧ q ∈ ends (s.finishStub rev)) := by
  cases s <;> cases rev <;> fin_cases i
  all_goals simp only [WindowSafe] at hs
  all_goals simp only [NearPoint,finish] at hq
  all_goals simp [chain,Data.path,tail,node,points,finishStub,finishOuter,finish,ends,Prod.ext_iff]
  all_goals try split_ifs
  all_goals omega

#print axioms start_window
#print axioms finish_window
#print axioms start_ends_window
#print axioms finish_ends_window

end CPGCanonicalConnector.Shape
