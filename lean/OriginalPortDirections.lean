import BookIncidenceVertices
import CyclePortDirections

/-! Exact arrival directions for every occupied original-clause port.
For a two-literal clause its third, dummy port receives the remaining vertical
direction. Directions match the already checked finite CPG template tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookCoordinates.Clause
open CPGCoordinateCertificate CPGCoreTemplatePorts

def portDirection (c : Clause) (lower : Bool) (k : Fin 3) : Fin 4 :=
  if k = 0 then 3
  else if c.two then (if k = 1 then 1 else if lower then 2 else 0)
  else if k = 1 then (if lower then 2 else 0) else 1

theorem portDirection_injective (c : Clause) (lower : Bool) :
    Function.Injective (c.portDirection lower) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> cases ht : c.two <;> cases lower <;> simp_all [portDirection]

theorem route_departure_outward (c : Clause) (M m x : Int) (hh : 1 < c.level m) (lower : Bool) :
    outward (if lower then 0 else 2) (pagePoint lower (2*x,2))
      ((c.routeOn M m x lower).getD 1 (0,0)) := by
  cases lower <;> by_cases hx : 2*x = c.center2 M m
  all_goals simp [routeOn,sheetPath,route,pagePoint,hx,HorizontalReflection.path,
    HorizontalReflection.point,outward]; omega

theorem route_arrival_outward {c : Clause} {M m : Int} (hc : c.Valid m)
    (hm : 0 < M) (hM : c.level m < M) (lower : Bool) (k : Fin 3) (hk : c.slotAllowed k) :
    let p := c.routeOn M m (c.slotX M m k) lower
    outward (c.portDirection lower k) (pagePoint lower (c.center2 M m,2*c.level m))
      (p.getD (p.length-2) (0,0)) := by
  have hlarge := valid_level_large hc
  have hcenter := center2_order hc hm (by omega) hM
  have hleft := ne_of_lt hcenter.1
  have hright := ne_of_gt hcenter.2
  cases ht : c.two <;> fin_cases k <;> cases lower
  all_goals simp [slotAllowed,ht] at hk
  all_goals simp only [center2,ht,Bool.false_eq_true,if_false,if_true] at hcenter hleft hright
  all_goals simp [routeOn,sheetPath,route,slotX,portDirection,pagePoint,center2,ht,hleft,hright,
    HorizontalReflection.path,HorizontalReflection.point,outward]; omega

#print axioms portDirection_injective
#print axioms route_departure_outward
#print axioms route_arrival_outward

end CPGBookCoordinates.Clause
