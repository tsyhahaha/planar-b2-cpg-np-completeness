import ConnectorChain

/-! Signed coordinate exchange and translation preserve the entire internal
chain contract, including free endpoints and unit-neighborhood bounds. -/

set_option autoImplicit false

namespace CPGConnectorChain
open CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths CPGIntegerRouteClearance

def signed (negative : Bool) (x : Int) : Int := if negative then -x else x

structure Frame where
  origin : Int × Int
  negativeX : Bool
  negativeY : Bool
  swap : Bool

namespace Frame

def point (F : Frame) (q : Int × Int) : Int × Int :=
  let p := (signed F.negativeX q.1,signed F.negativeY q.2)
  if F.swap then (F.origin.1+p.2,F.origin.2+p.1)
  else (F.origin.1+p.1,F.origin.2+p.2)

def inverse (F : Frame) (q : Int × Int) : Int × Int :=
  if F.swap then (signed F.negativeX (q.2-F.origin.2),signed F.negativeY (q.1-F.origin.1))
  else (signed F.negativeX (q.1-F.origin.1),signed F.negativeY (q.2-F.origin.2))

theorem inverse_point (F : Frame) (q : Int × Int) : F.inverse (F.point q) = q := by
  rcases F with ⟨o,nx,ny,s⟩
  cases nx <;> cases ny <;> cases s <;> simp [inverse,point,signed]

theorem point_inverse (F : Frame) (q : Int × Int) : F.point (F.inverse q) = q := by
  rcases F with ⟨o,nx,ny,s⟩
  cases nx <;> cases ny <;> cases s <;> simp [inverse,point,signed]

theorem injective (F : Frame) : Function.Injective F.point :=
  Function.LeftInverse.injective F.inverse_point

theorem surjective (F : Frame) : Function.Surjective F.point := fun q => ⟨F.inverse q,F.point_inverse q⟩

theorem onBox_map (F : Frame) (a b q : Int × Int) :
    onBox (F.point a) (F.point b) (F.point q) ↔ onBox a b q := by
  rcases F with ⟨o,nx,ny,s⟩
  cases nx <;> cases ny <;> cases s <;> simp only [point,signed,Bool.false_eq_true,if_false,if_true]
  all_goals simp only [onBox]; constructor <;> intro h <;> omega

theorem onBox_inverse (F : Frame) (a b q : Int × Int) :
    onBox (F.point a) (F.point b) q ↔ onBox a b (F.inverse q) := by
  simpa only [F.point_inverse] using F.onBox_map a b (F.inverse q)

theorem axial_map (F : Frame) (a b : Int × Int) (h : axial (a,b) = true) :
    axial (F.point a,F.point b) = true := by
  obtain ⟨hne,ha⟩ := axial_properties a b h
  apply axial_of_properties
  · exact fun he => hne (F.injective he)
  · rcases F with ⟨o,nx,ny,s⟩
    cases nx <;> cases ny <;> cases s <;> rcases ha with h|h <;>
      simp [point,signed,h]

theorem point_hit (F : Frame) (a b c d q : Int × Int)
    (hab : axial (a,b) = true) (hcd : axial (c,d) = true)
    (hi : intersection (a,b) (c,d) = .point q) :
    intersection (F.point a,F.point b) (F.point c,F.point d) = .point (F.point q) := by
  apply intersection_of_single _ _ (F.axial_map a b hab) (F.axial_map c d hcd)
  · have hq := (intersection_point_iff _ _ hab hcd q hi q).mpr rfl
    exact ⟨(F.onBox_map a b q).mpr hq.1,(F.onBox_map c d q).mpr hq.2⟩
  · intro r hr hs
    have he := (intersection_point_iff _ _ hab hcd q hi (F.inverse r)).mp
      ⟨(F.onBox_inverse a b r).mp hr,(F.onBox_inverse c d r).mp hs⟩
    exact (F.point_inverse r).symm.trans (congrArg F.point he)

def path (F : Frame) (p : Path) : Path := p.map F.point

theorem segments_map (F : Frame) (p : Path) :
    segments (F.path p) = (segments p).map (fun s => (F.point s.1,F.point s.2)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simpa [path,segments] using congrArg (List.cons (F.point a,F.point b)) ih

theorem trace_map (F : Frame) (p : Path) (q : Int × Int) :
    Trace (F.path p) (F.point q) ↔ Trace p q := by
  simp only [Trace,F.segments_map,List.mem_map,exists_exists_and_eq_and,F.onBox_map]

theorem three_checked_map (F : Frame) (a b c : Int × Int) (hp : pathCheck [a,b,c] = true) :
    pathCheck [F.point a,F.point b,F.point c] = true := by
  have h := (pathCheck_three a b c).mp hp
  exact (pathCheck_three _ _ _).mpr
    ⟨F.axial_map a b h.1,F.axial_map b c h.2.1,F.point_hit a b b c b h.1 h.2.1 h.2.2⟩

theorem unit_map (F : Frame) (p q : Int × Int) (h : NearPoint 1 1 p q) :
    NearPoint 1 1 (F.point p) (F.point q) := by
  rcases F with ⟨o,nx,ny,s⟩
  cases nx <;> cases ny <;> cases s <;> simp only [point,signed,Bool.false_eq_true,if_false,if_true]
  all_goals simp only [NearPoint,Int.one_mul] at h ⊢
  all_goals exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms onBox_map
#print axioms three_checked_map
#print axioms unit_map

end Frame

namespace Data

def map (C : Data) (F : Frame) : Data where
  node := fun i => F.point (C.node i)
  tail := fun i => F.point (C.tail i)

theorem valid_map (C : Data) (h : C.Valid) (F : Frame) : (C.map F).Valid := by
  constructor
  · intro i
    exact F.three_checked_map _ _ _ (h.checked i)
  · intro i j hij q
    obtain ⟨r,rfl⟩ := F.surjective q
    change (Trace (F.path (C.path i)) (F.point r) ∧ Trace (F.path (C.path j)) (F.point r)) ↔
      (j.val = i.val+1 ∧ F.point r = F.point (C.node j.castSucc))
    rw [F.trace_map,F.trace_map,F.injective.eq_iff]
    exact h.contact i j hij r
  · intro i j hne
    change ¬Trace (F.path (C.path j)) (F.point (C.tail i))
    rw [F.trace_map]
    exact h.free i j hne
  · intro i
    exact F.unit_map _ _ (h.unit i)

#print axioms valid_map

end Data
end CPGConnectorChain
