import OrientedRoutePerturbation
import HorizontalRouteDirections

/-! Transport the actual end directions and the long first segment to both
orientations. No length bound is asserted for the middle segment. -/

set_option autoImplicit false

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGCoreTemplatePorts

def flipDir (v : Bool) (d : Fin 4) : Fin 4 := if v then ⟨3-d.val,by omega⟩ else d

theorem flipDir_twice (v : Bool) (d : Fin 4) : flipDir v (flipDir v d) = d := by
  cases v <;> fin_cases d <;> rfl

theorem outward_flip (v : Bool) (d : Fin 4) (a b : Int × Int) :
    outward (flipDir v d) (flipPoint v a) (flipPoint v b) ↔ outward d a b := by
  cases v <;> fin_cases d <;> simp [flipDir,flipPoint,AxisSwap.point,outward]

def distance (a b : Int × Int) : Int := |b.1-a.1|+|b.2-a.2|

theorem distance_flip (v : Bool) (a b : Int × Int) :
    distance (flipPoint v a) (flipPoint v b) = distance a b := by
  cases v <;> simp [distance,flipPoint,AxisSwap.point,add_comm]

namespace OrientedForm

theorem adjusted_first_outward (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (d : Fin 4)
    (hd : outward d f.start (f.points.getD 1 (0,0))) :
    outward d a ((f.adjusted K a b).getD 1 (0,0)) := by
  have hd' := (outward_flip f.vertical d f.start (f.points.getD 1 (0,0))).mpr hd
  simp only [start,points,flipPath_getD,flipPoint_twice] at hd'
  have h := f.form.adjusted_first_outward hf hR hK _ _
    (f.near_start a ha) (f.near_finish b hb) (flipDir f.vertical d) hd'
  have hh := (outward_flip f.vertical (flipDir f.vertical d) _ _).mpr h
  simpa only [adjusted,flipPath_getD,flipDir_twice,flipPoint_twice] using hh

theorem adjusted_last_outward (f : OrientedForm) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (d : Fin 4)
    (hd : outward d f.finish (f.points.getD (f.points.length-2) (0,0))) :
    outward d b ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0)) := by
  have hd' := (outward_flip f.vertical d f.finish (f.points.getD (f.points.length-2) (0,0))).mpr hd
  simp only [finish,points,flipPath_getD,flipPath_length,flipPoint_twice] at hd'
  have h := f.form.adjusted_last_outward hf hR hK _ _
    (f.near_start a ha) (f.near_finish b hb) (flipDir f.vertical d) hd'
  have hh := (outward_flip f.vertical (flipDir f.vertical d) _ _).mpr h
  simpa only [adjusted,flipPath_getD,flipPath_length,flipDir_twice,flipPoint_twice] using hh

theorem adjusted_first_gap (f : OrientedForm) (hf : f.Valid) {K R D : Int}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 2*R+2*D+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    D ≤ distance a ((f.adjusted K a b).getD 1 (0,0)) := by
  have h := f.form.adjusted_first_gap hf hR hD hK _ _ (f.near_start a ha) (f.near_finish b hb)
  have hh : D ≤ distance (flipPoint f.vertical a)
      ((f.form.adjusted K (flipPoint f.vertical a) (flipPoint f.vertical b)).getD 1 (0,0)) := by
    unfold distance
    have := abs_nonneg (((f.form.adjusted K (flipPoint f.vertical a) (flipPoint f.vertical b)).getD 1 (0,0)).2
      -(flipPoint f.vertical a).2)
    omega
  rw [←distance_flip f.vertical] at hh
  simpa only [adjusted,flipPath_getD,flipPoint_twice] using hh

#print axioms adjusted_first_outward
#print axioms adjusted_last_outward
#print axioms adjusted_first_gap

end OrientedForm
end CPGRoutePerturbation
