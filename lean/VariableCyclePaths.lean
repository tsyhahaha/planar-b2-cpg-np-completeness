import BookSignedRoutes

/-! Explicit zero-, one-, and two-bend paths used by the variable cycles.
All trace statements concern every integer grid point, not sampled vertices. -/

set_option autoImplicit false

namespace CPGVariableCyclePaths
open CPGCoordinateCertificate CPGSegmentDirections

def Trace (path : Path) (p : Int × Int) : Prop :=
  ∃ s ∈ segments path, onBox s.1 s.2 p

def straight (x outer y : Int) : Path := [(x,y),(outer,y)]
def elbow (x outer y z : Int) : Path := [(x,y),(outer,y),(outer,z)]
def around (x outer center y z : Int) : Path := [(x,y),(outer,y),(outer,z),(center,z)]

theorem axial_horizontal {x t y : Int} (h : x ≠ t) : axial ((x,y),(t,y)) = true := by
  apply axial_of_properties
  · intro he
    exact h (congrArg Prod.fst he)
  · exact Or.inr rfl

theorem axial_vertical {x y z : Int} (h : y ≠ z) : axial ((x,y),(x,z)) = true := by
  apply axial_of_properties
  · intro he
    exact h (congrArg Prod.snd he)
  · exact Or.inl rfl

theorem horizontal_vertical {x t y z : Int} (hx : x ≠ t) (hy : y ≠ z) :
    intersection ((x,y),(t,y)) ((t,y),(t,z)) = .point (t,y) := by
  apply intersection_of_single _ _ (axial_horizontal hx) (axial_vertical hy) (t,y)
  · simp [onBox]
  · intro p hp hq
    simp only [onBox,min_self,max_self] at hp hq
    apply Prod.ext <;> dsimp <;> omega

theorem vertical_horizontal {x t y z : Int} (hx : x ≠ t) (hy : y ≠ z) :
    intersection ((x,y),(x,z)) ((x,z),(t,z)) = .point (x,z) := by
  apply intersection_of_single _ _ (axial_vertical hy) (axial_horizontal hx) (x,z)
  · simp [onBox]
  · intro p hp hq
    simp only [onBox,min_self,max_self] at hp hq
    apply Prod.ext <;> dsimp <;> omega

theorem straight_check {x t y : Int} (hx : x ≠ t) : pathCheck (straight x t y) = true :=
  (pathCheck_two _ _).mpr (axial_horizontal hx)

theorem elbow_check {x t y z : Int} (hx : x ≠ t) (hy : y ≠ z) :
    pathCheck (elbow x t y z) = true :=
  (pathCheck_three _ _ _).mpr ⟨axial_horizontal hx,axial_vertical hy,horizontal_vertical hx hy⟩

theorem around_check {x t c y z : Int} (hx : x ≠ t) (hc : t ≠ c) (hy : y ≠ z) :
    pathCheck (around x t c y z) = true := by
  apply (pathCheck_four _ _ _ _).mpr
  refine ⟨axial_horizontal hx,axial_vertical hy,axial_horizontal hc,
    horizontal_vertical hx hy,?_,vertical_horizontal hc hy⟩
  apply intersection_of_disjoint _ _ (axial_horizontal hx) (axial_horizontal hc)
  rintro p ⟨hp,hq⟩
  simp only [onBox,min_self,max_self] at hp hq
  exact hy (by omega)

theorem straight_trace (x t y : Int) (p : Int × Int) :
    Trace (straight x t y) p ↔ p.2 = y ∧ min x t ≤ p.1 ∧ p.1 ≤ max x t := by
  simp [Trace,straight,segments,onBox]
  omega

theorem elbow_trace (x t y z : Int) (p : Int × Int) :
    Trace (elbow x t y z) p ↔
      (p.2 = y ∧ min x t ≤ p.1 ∧ p.1 ≤ max x t) ∨
      (p.1 = t ∧ min y z ≤ p.2 ∧ p.2 ≤ max y z) := by
  simp [Trace,elbow,segments,onBox]
  omega

theorem around_trace (x t c y z : Int) (p : Int × Int) :
    Trace (around x t c y z) p ↔
      (p.2 = y ∧ min x t ≤ p.1 ∧ p.1 ≤ max x t) ∨
      (p.1 = t ∧ min y z ≤ p.2 ∧ p.2 ≤ max y z) ∨
      (p.2 = z ∧ min t c ≤ p.1 ∧ p.1 ≤ max t c) := by
  simp [Trace,around,segments,onBox]
  omega

#print axioms straight_check
#print axioms elbow_check
#print axioms around_check
#print axioms straight_trace
#print axioms elbow_trace
#print axioms around_trace

end CPGVariableCyclePaths
