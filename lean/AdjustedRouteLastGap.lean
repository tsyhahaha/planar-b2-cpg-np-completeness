import BookPlacedRoutes

/-! The actual last segment, like the first, is long. A midpoint route's
middle segment can still have length one. This distinguishes terminal-window
clearance from unnecessary assumptions on all segments. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths

namespace Form

theorem adjusted_last_gap (f : Form) (hf : f.Valid) {K R D : Int}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 2*R+2*D+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    D ≤ distance b ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0)) := by
  have hpos : 0 ≤ K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_abs_gap hpos hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      unfold adjusted
      split_ifs with hy
      · have hrev := abs_sub_comm a.1 b.1
        simp [distance,straight,hy]
        omega
      · have hh := midpoint_first_gap (a := b.1) (b := a.1) hD
          (show 2*D+2 ≤ |a.1-b.1| by rw [abs_sub_comm]; omega)
        simpa [distance,around,add_comm] using hh
  | corner x t y z =>
      have hy := coordinate_abs_gap hpos hf.2 ha.2.2 hb.2.2
      have hrev := abs_sub_comm a.2 b.2
      simp [adjusted,distance,elbow]
      omega
  | detour x u t y z =>
      have hx := coordinate_abs_gap hpos hf.2.1 (exact_near hR (x := u)) ⟨hb.1,hb.2.1⟩
      simp [adjusted,distance,around,abs_sub_comm]
      omega

end Form

namespace OrientedForm

theorem adjusted_last_gap (f : OrientedForm) (hf : f.Valid) {K R D : Int}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 2*R+2*D+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    D ≤ distance b ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0)) := by
  have h := f.form.adjusted_last_gap hf hR hD hK _ _ (f.near_start a ha) (f.near_finish b hb)
  rw [←distance_flip f.vertical] at h
  simpa only [adjusted,flipPath_getD,flipPath_length,flipPoint_twice] using h

end OrientedForm
end CPGRoutePerturbation

namespace CPGBookOccurrenceLayout.Input
open CPGRoutePerturbation CPGIntegerRouteClearance
variable {nv nc no : Nat}

theorem placedRoute_last_gap (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin no → Bool) (ha : S.Satisfies M a)
    (e : Incidence no) :
    1000 ≤ distance (S.clauseTip M a ha e)
      ((S.placedRoute M a ha e).getD ((S.placedRoute M a ha e).length-2) (0,0)) :=
  (S.routeForm M e).adjusted_last_gap (S.routeForm_valid hm hlevels e)
    (by decide : (0:Int) ≤ 20) (by decide) (by decide) _ _
    (by simpa only [S.routeForm_start] using S.variableTip_near M a e)
    (by simpa only [S.routeForm_finish] using S.clauseTip_near M a ha e)

#print axioms CPGRoutePerturbation.Form.adjusted_last_gap
#print axioms CPGRoutePerturbation.OrientedForm.adjusted_last_gap
#print axioms placedRoute_last_gap

end CPGBookOccurrenceLayout.Input
