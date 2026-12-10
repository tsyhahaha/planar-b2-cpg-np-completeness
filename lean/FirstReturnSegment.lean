import PlanarNodeOrbits

/-! Positive orbit segments with no retained point in their strict interior.
Endpoint membership is separate; it is required by the uniqueness theorem. -/

set_option autoImplicit false

namespace CPGFirstReturn
open Complexity

def First {A : Type} (p : A → A) (keep : A → Prop) (x y : A) : Prop :=
  ∃ k, 0 < k ∧ iterate p k x=y ∧ ∀ t, 0 < t → t < k → ¬keep (iterate p t x)

theorem one {A : Type} (p : A → A) (keep : A → Prop) (x : A) : First p keep x (p x) :=
  ⟨1,by omega,rfl,by intro t ht ht'; omega⟩

theorem weaken {A : Type} {p : A → A} {small large : A → Prop} {x y : A}
    (h : First p large x y) (hs : ∀ z, small z → large z) : First p small x y := by
  obtain ⟨k,hk,he,ha⟩ := h
  exact ⟨k,hk,he,fun t ht ht' hmem => ha t ht ht' (hs _ hmem)⟩

theorem append {A : Type} {p : A → A} {keep : A → Prop} {x y z : A}
    (hxy : First p keep x y) (hyz : First p keep y z) (hy : ¬keep y) : First p keep x z := by
  obtain ⟨a,ha,hax,havoid⟩ := hxy
  obtain ⟨b,hb,hby,hbvoid⟩ := hyz
  refine ⟨a+b,by omega,by rw [iterate_add,hax,hby],?_⟩
  intro t ht htab
  by_cases hta : t < a
  · exact havoid t ht hta
  · by_cases he : t=a
    · simpa only [he,hax] using hy
    · have hgt : 0 < t-a := by omega
      have hlt : t-a < b := by omega
      have hh := hbvoid (t-a) hgt hlt
      rw [show t=a+(t-a) by omega,iterate_add,hax]
      exact hh

theorem unique {A : Type} {p : A → A} {keep : A → Prop} {x y z : A}
    (hy : keep y) (hz : keep z) (hxy : First p keep x y) (hxz : First p keep x z) : y=z := by
  obtain ⟨a,ha,he,ha'⟩ := hxy
  obtain ⟨b,hb,hf,hb'⟩ := hxz
  have hab : a=b := by
    by_contra h
    rcases Nat.lt_or_gt_of_ne h with h|h
    · exact hb' a ha h (he ▸ hy)
    · exact ha' b hb h (hf ▸ hz)
  rw [←he,←hf,hab]

def Induces {A B : Type} (p : A → A) (q : B → B) (i : B → A) : Prop :=
  ∀ x, First p (Set.range i) (i x) (i (q x))

theorem induces_of_commute {A B : Type} (p : A → A) (q : B → B) (i : B → A)
    (hc : ∀ x, p (i x)=i (q x)) : Induces p q i := by
  intro x
  simpa only [hc x] using one p (Set.range i) (i x)

theorem induces_unique {A B : Type} {p : A → A} {q r : B → B} {i : B → A}
    (hi : Function.Injective i) (hq : Induces p q i) (hr : Induces p r i) : q=r := by
  funext x
  exact hi (unique ⟨q x,rfl⟩ ⟨r x,rfl⟩ (hq x) (hr x))

#print axioms append
#print axioms unique
#print axioms induces_unique

end CPGFirstReturn
