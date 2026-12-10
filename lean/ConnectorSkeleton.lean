import ConnectorIsometry
import Mathlib.Data.List.GetD

/-! Relate a five-path internal chain to its six skeleton vertices, in
either traversal order. Unit tails stay in the unit neighborhood of that
skeleton; their mutual contacts are provided by the chain contract. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGConnectorChain
open CPGCoordinateCertificate CPGVariableCyclePaths CPGSegmentDirections CPGIntegerRouteClearance

def orderedNode (p : Path) (rev : Bool) (i : Fin 6) : Int × Int :=
  p.getD (if rev then 5-i.val else i.val) (0,0)

theorem six_list_cases (p : Path) (hp : p.length = 6) : ∃ a b c d e f, p = [a,b,c,d,e,f] := by
  rcases p with _|⟨a,p⟩
  · simp at hp
  rcases p with _|⟨b,p⟩
  · simp at hp
  rcases p with _|⟨c,p⟩
  · simp at hp
  rcases p with _|⟨d,p⟩
  · simp at hp
  rcases p with _|⟨e,p⟩
  · simp at hp
  rcases p with _|⟨f,p⟩
  · simp at hp
  rcases p with _|⟨g,p⟩
  · exact ⟨a,b,c,d,e,f,rfl⟩
  · simp at hp

theorem ordered_segment_trace (p : Path) (hp : p.length = 6) (rev : Bool) (i : Fin 5)
    (q : Int × Int) (hq : onBox (orderedNode p rev i.castSucc) (orderedNode p rev ⟨i.val+1,by omega⟩) q) :
    Trace p q := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six_list_cases p hp
  cases rev <;> fin_cases i <;> simp [orderedNode] at hq
  all_goals have hr := (show ∀ a b : Int × Int, onBox a b q → onBox b a q from
    fun a b h => by simpa only [onBox,min_comm,max_comm] using h) _ _ hq
  all_goals solve
    | (refine ⟨(_, _),?_,hq⟩; simp [segments])
    | (refine ⟨(_, _),?_,hr⟩; simp [segments])

theorem Frame.getD_path (F : Frame) (p : Path) (i : Nat) (hi : i < p.length) :
    (F.path p).getD i (0,0) = F.point (p.getD i (0,0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [Frame.path] using hi),List.getD_eq_getElem _ _ hi]
  simp [Frame.path]

namespace Data

def SkeletonTrace (C : Data) (q : Int × Int) : Prop :=
  ∃ i : Fin 5, onBox (C.node i.castSucc) (C.node ⟨i.val+1,by omega⟩) q

theorem trace_neighborhood (C : Data) (h : C.Valid) (i : Fin 5) (q : Int × Int)
    (hq : Trace (C.path i) q) : ∃ p, C.SkeletonTrace p ∧ NearPoint 1 1 p q := by
  have htrace : Trace (C.path i) q ↔
      onBox (C.node ⟨i.val+1,by omega⟩) (C.node i.castSucc) q ∨
      onBox (C.node i.castSucc) (C.tail i) q := by simp [path,Trace,segments]
  rcases htrace.mp hq with hm|ht
  · refine ⟨q,⟨i,?_⟩,?_⟩
    · simpa [onBox,min_comm,max_comm] using hm
    · simp [NearPoint]
  · exact ⟨C.node i.castSucc,⟨i,by simp [onBox]⟩,C.tail_near_trace h i q ht⟩

theorem skeleton_of_nodes (C : Data) (p : Path) (hp : p.length = 6) (rev : Bool)
    (hn : ∀ i, C.node i = orderedNode p rev i) (q : Int × Int) (hq : C.SkeletonTrace q) :
    Trace p q := by
  obtain ⟨i,hi⟩ := hq
  rw [hn,hn] at hi
  exact ordered_segment_trace p hp rev i q hi

#print axioms trace_neighborhood
#print axioms skeleton_of_nodes

end Data
end CPGConnectorChain
