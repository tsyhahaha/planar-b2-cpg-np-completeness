import HorizontalRouteForms
import CoreTemplatePorts

/-! Actual adjusted first/last segment directions and a quantitative lower
bound for the first segment only. The midpoint dogleg may have a short middle
segment; no unjustified uniform length bound is imposed on it. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGRoutePerturbation
open CPGCoordinateCertificate CPGIntegerRouteClearance CPGVariableCyclePaths CPGCoreTemplatePorts

theorem coordinate_abs_gap {K R x y a b : Int} (hK : 0 ≤ K) (hne : x ≠ y)
    (ha : NearCoordinate K R x a) (hb : NearCoordinate K R y b) : K-2*R ≤ |b-a| := by
  rw [le_abs]
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · exact Or.inl (coordinate_gap hK hxy ha hb)
  · exact Or.inr (by have := coordinate_gap hK hyx hb ha; omega)

theorem midpoint_first_gap {a b D : Int} (_hD : 0 ≤ D) (h : 2*D+2 ≤ |b-a|) :
    D ≤ |(a+b)/2-a| := by
  rw [le_abs] at h ⊢
  omega

namespace Form

theorem adjusted_first_orientation (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    ((f.adjusted K a b).getD 1 (0,0)).2 = a.2 ∧
    (a.1 < ((f.adjusted K a b).getD 1 (0,0)).1 ↔ f.start.1 < (f.points.getD 1 (0,0)).1) ∧
    (((f.adjusted K a b).getD 1 (0,0)).1 < a.1 ↔ (f.points.getD 1 (0,0)).1 < f.start.1) := by
  have hK' : 2*R < K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_order hR hK' hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hr := coordinate_order hR hK' (Ne.symm hf) ⟨hb.1,hb.2.1⟩ ⟨ha.1,ha.2.1⟩
      have hm := midpoint_separated hR hK hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      unfold adjusted
      split_ifs with hy <;> simp [points,start,straight,around] <;> omega
  | corner x t y z =>
      have hx := coordinate_order hR hK' hf.1 ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hr := coordinate_order hR hK' (Ne.symm hf.1) ⟨hb.1,hb.2.1⟩ ⟨ha.1,ha.2.1⟩
      simpa [adjusted,points,start,elbow] using And.intro hx.1 hr.1
  | detour x u t y z =>
      have hx := coordinate_order hR hK' hf.1 ⟨ha.1,ha.2.1⟩ (exact_near hR (x := u))
      have hr := coordinate_order hR hK' (Ne.symm hf.1) (exact_near hR (x := u)) ⟨ha.1,ha.2.1⟩
      simpa [adjusted,points,start,around] using And.intro hx.1 hr.1

theorem adjusted_first_outward (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (d : Fin 4)
    (hd : outward d f.start (f.points.getD 1 (0,0))) :
    outward d a ((f.adjusted K a b).getD 1 (0,0)) := by
  have h := f.adjusted_first_orientation hf hR hK a b ha hb
  have hy : (f.points.getD 1 (0,0)).2 = f.start.2 := by cases f <;> rfl
  fin_cases d <;> simp [outward] at hd h hy ⊢ <;> omega

theorem adjusted_last_outward (f : Form) (hf : f.Valid) {K R : Int}
    (hR : 0 ≤ R) (hK : 2*R+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) (d : Fin 4)
    (hd : outward d f.finish (f.points.getD (f.points.length-2) (0,0))) :
    outward d b ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0)) := by
  have hK' : 2*R < K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_order hR hK' hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      have hr := coordinate_order hR hK' (Ne.symm hf) ⟨hb.1,hb.2.1⟩ ⟨ha.1,ha.2.1⟩
      have hm := midpoint_separated hR hK hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      unfold adjusted
      split_ifs with hy
      all_goals fin_cases d <;> simp [outward,finish,points,straight,around] at hd ⊢ <;> omega
  | corner x t y z =>
      have hy := coordinate_order hR hK' hf.2 ha.2.2 hb.2.2
      have hr := coordinate_order hR hK' (Ne.symm hf.2) hb.2.2 ha.2.2
      fin_cases d <;> simp [outward,finish,points,adjusted,elbow] at hd ⊢ <;> omega
  | detour x u t y z =>
      have hx := coordinate_order hR hK' hf.2.1 (exact_near hR (x := u)) ⟨hb.1,hb.2.1⟩
      have hr := coordinate_order hR hK' (Ne.symm hf.2.1) ⟨hb.1,hb.2.1⟩ (exact_near hR (x := u))
      fin_cases d <;> simp [outward,finish,points,adjusted,around] at hd ⊢ <;> omega

theorem adjusted_first_gap (f : Form) (hf : f.Valid) {K R D : Int}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 2*R+2*D+2 ≤ K) (a b : Int × Int)
    (ha : NearPoint K R f.start a) (hb : NearPoint K R f.finish b) :
    D ≤ |((f.adjusted K a b).getD 1 (0,0)).1-a.1| := by
  have hpos : 0 ≤ K := by omega
  cases f with
  | line x t y =>
      have hx := coordinate_abs_gap hpos hf ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      unfold adjusted
      split_ifs with hy
      · simp only [straight,List.getD_cons_succ,List.getD_cons_zero]
        omega
      · simp only [around,List.getD_cons_succ,List.getD_cons_zero]
        exact midpoint_first_gap hD (by omega)
  | corner x t y z =>
      have hx := coordinate_abs_gap hpos hf.1 ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
      simpa only [adjusted,elbow,List.getD_cons_succ,List.getD_cons_zero,Prod.fst] using
        (show D ≤ |b.1-a.1| by omega)
  | detour x u t y z =>
      have hx := coordinate_abs_gap hpos hf.1 ⟨ha.1,ha.2.1⟩ (exact_near hR (x := u))
      simpa only [adjusted,around,List.getD_cons_succ,List.getD_cons_zero,Prod.fst] using
        (show D ≤ |K*u-a.1| by omega)

#print axioms adjusted_first_outward
#print axioms adjusted_last_outward
#print axioms adjusted_first_gap

end Form
end CPGRoutePerturbation
