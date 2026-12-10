import ConnectorChain

/-! Canonical horizontal-first connectors. The first segment points east;
the middle segment, when present, points north. Unit tails point away from
the other horizontal leg. Both traversal directions are constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace CPGCanonicalConnector
open CPGCoordinateCertificate CPGConnectorChain CPGVariableCyclePaths CPGIntegerRouteClearance

inductive Shape where
  | line (L : Int)
  | corner (L H : Int)
  | detour (L H T : Int)

namespace Shape

def Valid : Shape → Prop
  | .line L => 1000 ≤ L
  | .corner L H => 1000 ≤ L ∧ 0 < H
  | .detour L H T => 1000 ≤ L ∧ 0 < H ∧ T ≠ L

def points : Shape → Path
  | .line L => [(0,0),(100,0),(200,0),(300,0),(400,0),(L,0)]
  | .corner L H => [(0,0),(100,0),(200,0),(300,0),(L,0),(L,H)]
  | .detour L H T => [(0,0),(100,0),(200,0),(L,0),(L,H),(T,H)]

def node (s : Shape) (rev : Bool) (i : Fin 6) : Int × Int :=
  s.points.getD (if rev then 5-i.val else i.val) (0,0)

def tail (s : Shape) (rev : Bool) (i : Fin 5) : Int × Int :=
  let p := s.node rev i.castSucc
  match s,rev with
  | .line _,_ => (p.1,p.2+1)
  | .corner L _,false => if i.val < 4 then (p.1,p.2-1) else (L+1,0)
  | .corner L H,true => if i.val = 0 then (L+1,H) else (p.1,p.2-1)
  | .detour L H _,false => if i.val < 3 then (p.1,p.2-1) else if i.val = 3 then (L+1,0) else (L,H+1)
  | .detour L H T,true => if i.val = 0 then (T,H+1) else if i.val = 1 then
      (L+(if T < L then 1 else -1),H) else (p.1,p.2-1)

def chain (s : Shape) (rev : Bool) : Data where
  node := s.node rev
  tail := s.tail rev

theorem trace_three (a b c q : Int × Int) :
    Trace [a,b,c] q ↔ CPGSegmentDirections.onBox a b q ∨ CPGSegmentDirections.onBox b c q := by
  simp [Trace,segments]

theorem vh_check {x t y z : Int} (hx : x ≠ t) (hy : y ≠ z) :
    pathCheck [(x,y),(x,z),(t,z)] = true :=
  (pathCheck_three _ _ _).mpr ⟨axial_vertical hy,axial_horizontal hx,vertical_horizontal hx hy⟩

theorem unit (s : Shape) (rev : Bool) (i : Fin 5) :
    NearPoint 1 1 ((s.chain rev).node i.castSucc) ((s.chain rev).tail i) := by
  cases s <;> cases rev <;> fin_cases i <;> simp [chain,tail,node,points,NearPoint]
  all_goals try split_ifs
  all_goals omega

theorem checked (s : Shape) (hs : s.Valid) (rev : Bool) (i : Fin 5) :
    pathCheck ((s.chain rev).path i) = true := by
  cases s <;> cases rev <;> fin_cases i
  all_goals simp only [Valid] at hs
  all_goals simp [chain,Data.path,tail,node,points]
  all_goals try split_ifs
  all_goals solve
    | exact elbow_check (by omega) (by omega)
    | exact vh_check (by omega) (by omega)

theorem free (s : Shape) (hs : s.Valid) (rev : Bool) (i j : Fin 5) (hne : i ≠ j) :
    ¬Trace ((s.chain rev).path j) ((s.chain rev).tail i) := by
  cases s <;> cases rev <;> fin_cases i <;> fin_cases j
  all_goals simp only [Valid] at hs
  all_goals try contradiction
  all_goals simp [chain,Data.path,tail,node,points,trace_three,CPGSegmentDirections.onBox]
  all_goals try split_ifs
  all_goals omega

theorem contact (s : Shape) (hs : s.Valid) (rev : Bool) (i j : Fin 5) (hij : i.val < j.val)
    (q : Int × Int) :
    (Trace ((s.chain rev).path i) q ∧ Trace ((s.chain rev).path j) q) ↔
      (j.val = i.val+1 ∧ q = (s.chain rev).node j.castSucc) := by
  cases s <;> cases rev <;> fin_cases i <;> fin_cases j
  all_goals simp only [Valid] at hs
  all_goals norm_num at hij
  all_goals simp [chain,Data.path,tail,node,points,trace_three,CPGSegmentDirections.onBox]
  all_goals try simp only [Prod.ext_iff]
  all_goals try split_ifs
  all_goals omega

theorem valid (s : Shape) (hs : s.Valid) (rev : Bool) : (s.chain rev).Valid :=
  ⟨s.checked hs rev,s.contact hs rev,s.free hs rev,s.unit rev⟩

#print axioms checked
#print axioms free
#print axioms contact
#print axioms valid

end Shape
end CPGCanonicalConnector
