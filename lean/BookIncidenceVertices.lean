import BookFullIncidence

/-! Distinct vertex locations and exact endpoints for the full normalized
incidence layout. This is still before local CPG-template substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookOccurrenceLayout.Input
open CPGBookCoordinates CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths

variable {nv nc no : Nat}

theorem original_height (S : Input nv nc no) (M : Int) (c : Fin nc) :
    if S.lower c then (S.originalPoint M c).2 ≤ -20 else 20 ≤ (S.originalPoint M c).2 := by
  have h := Clause.valid_level_large (S.valid c)
  cases hp : S.lower c <;> simp [originalPoint,Clause.pagePoint,HorizontalReflection.point,hp] <;> omega

theorem original_ne_low (S : Input nv nc no) (M : Int) (c : Fin nc) (q : Int × Int)
    (hl : -4 ≤ q.2) (hr : q.2 ≤ 4) : S.originalPoint M c ≠ q := by
  intro he
  have h := S.original_height M c
  rw [he] at h
  cases hp : S.lower c <;> simp only [hp,Bool.false_eq_true,if_false,if_true] at h <;> omega

theorem original_point_injective (S : Input nv nc no) (M : Int) :
    Function.Injective (S.originalPoint M) := by
  intro c d he
  have hy := congrArg Prod.snd he
  have hc := Clause.valid_level_large (S.valid c)
  have hd := Clause.valid_level_large (S.valid d)
  have hlevel : (S.clause c).level nc = (S.clause d).level nc := by
    cases hp : S.lower c <;> cases hq : S.lower d <;>
      simp [originalPoint,Clause.pagePoint,HorizontalReflection.point,hp,hq] at hy <;> omega
  have hi := height_injective_index (show (0:Int) ≤ nc by omega)
    (S.valid c).1 (S.valid c).2.1 (S.valid d).1 (S.valid d).2.1
    (S.clause c).two (S.clause d).two hlevel
  rw [S.index,S.index] at hi
  exact Fin.ext (by omega)

theorem clause_location_injective (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) : Function.Injective (S.clauseLocation M) := by
  intro a b he
  have hb := S.layout_bounded hm hlevels
  have hd := S.layout_distinct hm hlevels
  rcases a with c|o <;> rcases b with d|r
  · exact congrArg Sum.inl (S.original_point_injective M he)
  · have box := (S.layout M).route_in_box hm hb r false _ ((S.layout M).center_on_own_route M r false)
    exact False.elim (S.original_ne_low M c _ box.2.2.1 box.2.2.2 he)
  · have box := (S.layout M).route_in_box hm hb o false _ ((S.layout M).center_on_own_route M o false)
    exact False.elim (S.original_ne_low M d _ box.2.2.1 box.2.2.2 he.symm)
  · exact congrArg Sum.inr ((S.layout M).clause_injective hm hb hd he)

theorem clause_location_ne_copy (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (a : Fin nc ⊕ Fin no) (r : Fin no) :
    S.clauseLocation M a ≠ (S.layout M).copyPoint r := by
  rcases a with c|o
  · have box := (S.layout M).copy_in_box hm (S.layout_bounded hm hlevels) r
    exact S.original_ne_low M c _ box.2.2.1 box.2.2.2
  · exact (S.layout M).clause_ne_copy hm (S.layout_bounded hm hlevels) (S.layout_distinct hm hlevels) o r

def vertexPoint (S : Input nv nc no) (M : Int) : (Fin no ⊕ (Fin nc ⊕ Fin no)) → Int × Int
  | .inl o => (S.layout M).copyPoint o
  | .inr c => S.clauseLocation M c

theorem vertexPoint_injective (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) : Function.Injective (S.vertexPoint M) := by
  intro a b he
  rcases a with o|c <;> rcases b with r|d
  · exact congrArg Sum.inl ((S.layout M).copy_injective hm
      (S.layout_bounded hm hlevels) (S.layout_distinct hm hlevels) he)
  · exact False.elim (S.clause_location_ne_copy hm hlevels d o he.symm)
  · exact False.elim (S.clause_location_ne_copy hm hlevels c r he)
  · exact congrArg Sum.inr (S.clause_location_injective hm hlevels he)

theorem original_endpoints (S : Input nv nc no) (M : Int) (o : Fin no) :
    (S.originalRoute M o).headD (0,0) = (S.layout M).copyPoint o ∧
    (S.originalRoute M o).getLastD (0,0) = S.originalPoint M (S.sat.source.clause o) ∧
    2 ≤ (S.originalRoute M o).length ∧ (S.originalRoute M o).length ≤ 4 := by
  unfold originalRoute Clause.routeOn Clause.sheetPath
  cases hp : S.lower (S.sat.source.clause o)
  all_goals simp only [hp,Bool.false_eq_true,if_false,if_true]
  all_goals unfold Clause.route
  all_goals split_ifs
  all_goals simp [originalPoint,Clause.pagePoint,HorizontalReflection.path,HorizontalReflection.point,
    CPGVariableCycleRouting.Layout.copyPoint,CPGVariableCycleRouting.Layout.y,layout,hp]

theorem incidence_endpoints (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.incidencePath M e).headD (0,0) = (S.layout M).copyPoint (S.incidenceVariable M e) ∧
    (S.incidencePath M e).getLastD (0,0) = S.clauseLocation M (S.incidenceClause e) ∧
    2 ≤ (S.incidencePath M e).length ∧ (S.incidencePath M e).length ≤ 4 := by
  rcases e with o|⟨o,b⟩
  · exact S.original_endpoints M o
  · exact ⟨(S.layout M).route_first M o b,(S.layout M).route_last M o b,(S.layout M).route_length M o b⟩

#print axioms original_point_injective
#print axioms clause_location_injective
#print axioms vertexPoint_injective
#print axioms original_endpoints
#print axioms incidence_endpoints

end CPGBookOccurrenceLayout.Input
