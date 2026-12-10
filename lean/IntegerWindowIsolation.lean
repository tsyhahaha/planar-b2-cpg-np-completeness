import PerturbationIntervals

/-! A scaled integer vertex window can meet a segment tube only if the
original segment contains that vertex. This concerns exact integer spacing. -/

set_option autoImplicit false

namespace CPGIntegerRouteClearance
open CPGSegmentDirections

theorem nearPoint_unique {K R : Int} (hR : 0 ≤ R) (hK : 2*R < K)
    (a b q : Int × Int) (ha : NearPoint K R a q) (hb : NearPoint K R b q) : a = b := by
  have hx := interval_overlap hR hK (le_refl a.1) (le_refl b.1)
    ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
  have hy := interval_overlap hR hK (le_refl a.2) (le_refl b.2) ha.2.2 hb.2.2
  exact Prod.ext (by omega) (by omega)

theorem tube_nearPoint_original {K R : Int} (hR : 0 ≤ R) (hK : 2*R < K)
    (a b p q : Int × Int) (ht : Tube K R a b q) (hp : NearPoint K R p q) :
    onBox a b p := by
  have hx := interval_overlap hR hK (min_le_max : min a.1 b.1 ≤ max a.1 b.1)
    (le_refl p.1) ht.1 ⟨hp.1,hp.2.1⟩
  have hy := interval_overlap hR hK (min_le_max : min a.2 b.2 ≤ max a.2 b.2)
    (le_refl p.2) ht.2 hp.2.2
  unfold onBox
  omega

theorem tube_avoids_vertex_window {K R : Int} (hR : 0 ≤ R) (hK : 2*R < K)
    (a b p : Int × Int) (hp : ¬onBox a b p) (q : Int × Int) :
    ¬(Tube K R a b q ∧ NearPoint K R p q) :=
  fun h => hp (tube_nearPoint_original hR hK a b p q h.1 h.2)

#print axioms nearPoint_unique
#print axioms tube_nearPoint_original
#print axioms tube_avoids_vertex_window

end CPGIntegerRouteClearance
