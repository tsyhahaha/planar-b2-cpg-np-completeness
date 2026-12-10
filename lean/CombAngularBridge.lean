import CombOccurrenceBridge
import BookAngularOrder
import Complexity.Planar.CombFaces

/-! Relate the actual pinned source's angular keys to the book coordinates,
including its unsorted lower-page literal order. No embedding order is changed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGBookSource
open Complexity.Planar Complexity.SAT Complexity.Planar.Comb CPGBookCoordinates.Clause

private theorem literals_cases {c : Complexity.SAT.Clause}
    (h : c.length = 2 ∨ c.length = 3) :
    (∃ a b, c = [a,b]) ∨ (∃ a b d, c = [a,b,d]) := by
  rcases h with h|h
  · match c, h with
    | [a,b], _ => exact Or.inl ⟨a,b,rfl⟩
  · match c, h with
    | [a,b,d], _ => exact Or.inr ⟨a,b,d,rfl⟩

private theorem cast_reflect {K v : Nat} (h : v < K) :
    ((K-1-v : Nat) : Int) = (K : Int)-1-v := by omega

theorem key_at_top {f : CNF} (j : Fin f.length)
    (hlen : f[j].length = 2 ∨ f[j].length = 3) (hs : sideOf f[j] = true)
    (k : Fin 3) (hk : k.val < f[j].length) :
    (key f (off f j.val+k.val) : Int) =
      (sourceClause j.val f[j]).angularKey (nK f) f.length k := by
  have ho := occ_eq f j.val k.val j.isLt (by simpa only [kl_of_lt f _ j.isLt,Fin.getElem_fin] using hk)
  simp only [key,ho.1,ho.2,hi,lo,ov,opos,isTop_eq j.isLt,kl_of_lt f _ j.isLt]
  rcases literals_cases hlen with ⟨a,b,hc⟩|⟨a,b,c,hc⟩ <;> fin_cases k
  all_goals simp_all [sourceClause,svars,ofPositions,angularKey,startKey,endKey,midKey,
    vr,cl,Fin.getElem_fin,
    Nat.cast_sub j.isLt.le]

theorem key_at_bottom {f : CNF} (j : Fin f.length)
    (hlen : f[j].length = 2 ∨ f[j].length = 3) (hs : sideOf f[j] = false)
    (k : Fin 3) (hk : k.val < f[j].length) :
    (key f (off f j.val+originalSlot f[j] k.val) : Int) =
      ((sourceClause j.val f[j]).reflected (nK f)).angularKey (nK f) f.length
        ((sourceClause j.val f[j]).reflectedSlot k) := by
  have ho := occ_eq f j.val (originalSlot f[j] k.val) j.isLt (by
    rw [kl_of_lt]
    exact originalSlot_lt _ hk)
  have bound : ∀ l ∈ f[j], l.var < nK f :=
    (variableCount_spec f).1 _ (List.getElem_mem j.isLt)
  simp only [key,ho.1,ho.2,hi,lo,ov,opos,isTop_eq j.isLt,kl_of_lt f _ j.isLt]
  rcases literals_cases hlen with ⟨a,b,hc⟩|⟨a,b,c,hc⟩ <;> fin_cases k
  all_goals simp_all [originalSlot,sourceClause,svars,ofPositions,angularKey,startKey,endKey,midKey,
    reflected,reflectedSlot,vr,cl,Fin.getElem_fin,
    Nat.cast_sub j.isLt.le]
  all_goals try simp only [cast_reflect (show a.var < nK f by omega),
    cast_reflect (show b.var < nK f by omega)]
  all_goals first
    | (simp only [cast_reflect (show c.var < nK f by omega)]; ring_nf; simp)
    | (ring_nf; simp)

#print axioms key_at_top
#print axioms key_at_bottom

end CPGBookSource
