import CycleStemSeparation

/-! The actual occurrence coordinates determined by clause slots, together
with their box bounds and injectivity. The finite source instance still has
to be instantiated from the pinned Grid construction; this interface does
not assume route separation or satisfiability of that instance. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookCoordinates.Clause

def slotAllowed (c : Clause) (k : Fin 3) : Prop := c.two = true → k ≠ 2
def slotPosition (c : Clause) (k : Fin 3) : Int :=
  if k = 0 then c.left else if c.two then c.right else if k = 1 then c.mid else c.right
def slotX (c : Clause) (M m : Int) (k : Fin 3) : Int :=
  if k = 0 then c.lx M m else if c.two then c.rx M m else if k = 1 then c.mx M else c.rx M m

theorem slot_legAt (c : Clause) (M m : Int) (k : Fin 3) (hk : c.slotAllowed k) :
    c.LegAt M m (c.slotPosition k) (c.slotX M m k) := by
  fin_cases k <;> cases ht : c.two <;>
    simp_all [slotAllowed,slotPosition,slotX,LegAt]

theorem slotX_injective {c : Clause} {M m : Int} (hc : c.Valid m)
    (hm : 0 < M) (hh : c.level m < M) (i j : Fin 3)
    (hi : c.slotAllowed i) (hj : c.slotAllowed j)
    (he : c.slotX M m i = c.slotX M m j) : i = j := by
  have hc0 : 0 < c.level m := by have := valid_level_large hc; omega
  have hlr := lr_order hc hm hc0 hh
  have hmid := middle_order hc (hm := hm) (hh := hc0) (hh' := hh)
  fin_cases i <;> fin_cases j <;> cases ht : c.two
  all_goals simp_all [slotAllowed,slotX]

#print axioms slotX_injective

end CPGBookCoordinates.Clause

namespace CPGBookOccurrenceLayout
open CPGBookCoordinates CPGVariableCycleRouting

structure Input (nv nc no : Nat) where
  sat : CPGSATNormalization.Input nv nc no
  clause : Fin nc → Clause
  lower : Fin nc → Bool
  valid : ∀ c, (clause c).Valid nc
  index : ∀ c, (clause c).index = c.val
  slot_valid : ∀ o, (clause (sat.source.clause o)).slotAllowed (sat.slot o)
  position : ∀ o, (clause (sat.source.clause o)).slotPosition (sat.slot o) = (sat.source.var o).val
  laminar : ∀ c d, c ≠ d → lower c = lower d → (clause c).Laminar (clause d)

namespace Input
variable {nv nc no : Nat}

def layout (S : Input nv nc no) (M : Int) : Layout no nv where
  var := S.sat.source.var
  lower o := S.lower (S.sat.source.clause o)
  x o := (S.clause (S.sat.source.clause o)).slotX M nc (S.sat.slot o)

theorem layout_legAt (S : Input nv nc no) (M : Int) (o : Fin no) :
    (S.clause (S.sat.source.clause o)).LegAt M nc ((S.layout M).var o).val ((S.layout M).x o) := by
  have h := Clause.slot_legAt (S.clause (S.sat.source.clause o)) M nc (S.sat.slot o) (S.slot_valid o)
  rw [S.position] at h
  exact h

theorem layout_bounded (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) : (S.layout M).Bounded M := by
  intro o
  have hc0 : 0 < (S.clause (S.sat.source.clause o)).level nc := by
    have := Clause.valid_level_large (S.valid (S.sat.source.clause o))
    omega
  exact Clause.legAt_band hm hc0 (hlevels _) (S.layout_legAt M o)

theorem layout_distinct (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) : (S.layout M).Distinct := by
  intro a b _ hpage he
  by_cases hc : S.sat.source.clause a = S.sat.source.clause b
  · have hslot : S.sat.slot a = S.sat.slot b := by
      apply Clause.slotX_injective (S.valid (S.sat.source.clause a)) hm (hlevels _)
        (S.sat.slot a) (S.sat.slot b) (S.slot_valid a)
      · simpa only [hc] using S.slot_valid b
      · change (S.clause (S.sat.source.clause a)).slotX M nc (S.sat.slot a) =
          (S.clause (S.sat.source.clause b)).slotX M nc (S.sat.slot b) at he
        simpa only [hc] using he
    exact S.sat.slots_injective (Prod.ext hc hslot)
  · have hindex : (S.clause (S.sat.source.clause a)).index ≠
        (S.clause (S.sat.source.clause b)).index := by
      rw [S.index,S.index]
      intro h
      exact hc (Fin.ext (by omega))
    have hne := Clause.same_page_starts_distinct
      (S.valid (S.sat.source.clause a)) (S.valid (S.sat.source.clause b)) hm
      (hlevels _) (hlevels _) (Clause.legAt_leg (S.layout_legAt M a))
      (Clause.legAt_leg (S.layout_legAt M b)) hindex (S.laminar _ _ hc hpage)
    exact False.elim (hne he)

def normalized (S : Input nv nc no) (M : Int) :=
  CPGGeometricOccurrenceOrder.normalized S.sat (S.layout M).lower (S.layout M).x

theorem normalized_satisfiable_iff (S : Input nv nc no) (M : Int) :
    (S.normalized M).Satisfiable ↔ S.sat.source.Satisfiable :=
  CPGGeometricOccurrenceOrder.normalized_satisfiable_iff S.sat (S.layout M).lower (S.layout M).x

/-- The constructed cyclic route meets an actual original-clause incidence
only at the matching copy vertex. No route-disjointness premise is supplied. -/
theorem original_collision_only_start (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (o r : Fin no) (incoming : Bool)
    (q : Int × Int)
    (hcycle : CPGVariableCyclePaths.Trace ((S.layout M).route M o incoming) q)
    (horiginal : CPGVariableCyclePaths.Trace
      ((S.clause (S.sat.source.clause r)).routeOn M nc ((S.layout M).x r) ((S.layout M).lower r)) q) :
    r = (S.layout M).chosen o incoming ∧ q = (S.layout M).copyPoint r :=
  (S.layout M).original_collision_only_start hm (S.layout_bounded hm hlevels)
    (S.layout_distinct hm hlevels) o r incoming _ (S.valid _) (hlevels _)
    (S.layout_legAt M r) q hcycle horiginal

#print axioms layout_bounded
#print axioms layout_distinct
#print axioms normalized_satisfiable_iff
#print axioms original_collision_only_start

end Input
end CPGBookOccurrenceLayout
