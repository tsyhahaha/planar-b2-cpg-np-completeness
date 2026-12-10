import BookOccurrenceLayout

/-! The integer form of the Comb angular key is opposite to the actual
horizontal order of legs on a page. Reflection handles the lower page without
changing the clause-index tie break. The bridge to Comb.key is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGBookCoordinates.Clause

def startKey (c : Clause) (m : Int) : Int :=
  (2*c.right + if c.two then 1 else 0)*(m+1)+c.index
def endKey (c : Clause) (K m : Int) : Int :=
  (2*(K+1+c.left) + if c.two then 0 else 1)*(m+1)+(m-c.index)
def midKey (K m : Int) : Int := 2*K*(m+1)+m
def angularKey (c : Clause) (K m : Int) (k : Fin 3) : Int :=
  if k = 0 then c.startKey m
  else if c.two then c.endKey K m
  else if k = 1 then midKey K m else c.endKey K m

theorem startKey_level (c : Clause) (m : Int) :
    c.startKey m = c.level m + 2*c.left*(m+1)-10 := by
  cases ht : c.two <;> simp [startKey,level,span,height,ht] <;> ring

theorem endKey_level (c : Clause) (K m : Int) :
    c.endKey K m = -c.level m + 2*(K+1+c.right)*(m+1)+(m+1)+m+10 := by
  cases ht : c.two <;> simp [endKey,level,span,height,ht] <;> ring

theorem startKey_lt_midKey {c : Clause} {K m : Int} (hc : c.Valid m)
    (hb : c.right < K) : c.startKey m < midKey K m := by
  have hm : 0 ≤ m := by have := hc.1; have := hc.2.1; omega
  have hi := hc.2.1
  cases ht : c.two <;> simp only [startKey,midKey,ht,ite_true,Bool.false_eq_true,ite_false]
  all_goals nlinarith

theorem midKey_lt_endKey {c : Clause} {K m : Int} (hc : c.Valid m)
    (hb : 0 ≤ c.left) : midKey K m < c.endKey K m := by
  have hm : 0 ≤ m := by have := hc.1; have := hc.2.1; omega
  have hi := hc.2.1
  cases ht : c.two <;> simp only [endKey,midKey,ht,ite_true,Bool.false_eq_true,ite_false]
  all_goals nlinarith

theorem angularKey_order {c d : Clause} {K M m : Int} (hc : c.Valid m) (hd : d.Valid m)
    (hc0 : 0 ≤ c.left) (hd0 : 0 ≤ d.left) (hcK : c.right < K) (hdK : d.right < K)
    (hcM : c.level m < M) (hdM : d.level m < M)
    (i j : Fin 3) (hi : c.slotAllowed i) (hj : d.slotAllowed j)
    (hp : c.slotPosition i = d.slotPosition j) :
    c.angularKey K m i < d.angularKey K m j ↔ d.slotX M m j < c.slotX M m i := by
  have cs := startKey_lt_midKey hc hcK
  have ds := startKey_lt_midKey hd hdK
  have ce := midKey_lt_endKey (K := K) hc hc0
  have de := midKey_lt_endKey (K := K) hd hd0
  have csl := startKey_level c m
  have dsl := startKey_level d m
  have cel := endKey_level c K m
  have del := endKey_level d K m
  have hcL : 0 < c.level m := by have := valid_level_large hc; omega
  have hdL : 0 < d.level m := by have := valid_level_large hd; omega
  have hm : 0 < M := by omega
  fin_cases i <;> fin_cases j <;> cases ct : c.two <;> cases dt : d.two
  all_goals simp_all [slotAllowed,slotPosition,angularKey,slotX]
  all_goals simp only [lx,rx,mx,start,finish,middle]
  all_goals simp only [hp] at *
  all_goals omega

def reflected (c : Clause) (K : Int) : Clause :=
  ⟨K-1-c.right,K-1-c.mid,K-1-c.left,c.two,c.index⟩

def reflectedSlot (c : Clause) (k : Fin 3) : Fin 3 :=
  if c.two then if k = 0 then 1 else 0
  else if k = 0 then 2 else if k = 1 then 1 else 0

theorem reflected_valid {c : Clause} {K m : Int} (hc : c.Valid m) :
    (c.reflected K).Valid m := by
  rcases hc with ⟨hi,hi',hl,hm⟩
  simp only [reflected,Valid]
  refine ⟨hi,hi',by omega,fun h => ?_⟩
  have := hm h
  omega

theorem reflected_level (c : Clause) (K m : Int) : (c.reflected K).level m = c.level m := by
  simp only [reflected,level,span]
  congr 1
  ring

theorem reflected_slot {c : Clause} (K M m : Int) (k : Fin 3) (hk : c.slotAllowed k) :
    (c.reflected K).slotAllowed (c.reflectedSlot k) ∧
    (c.reflected K).slotPosition (c.reflectedSlot k) = K-1-c.slotPosition k ∧
    (c.reflected K).slotX M m (c.reflectedSlot k) = 10*M*(K-1)-c.slotX M m k := by
  fin_cases k <;> cases ht : c.two
  all_goals simp_all [slotAllowed,reflectedSlot,reflected,slotPosition,slotX,
    lx,rx,mx,start,finish,middle,level,span,height] <;> ring

/-- On the lower page the actual horizontal order agrees with the oriented
Comb key, since physical reflection reverses it once more. -/
theorem reflected_angularKey_order {c d : Clause} {K M m : Int}
    (hc : c.Valid m) (hd : d.Valid m)
    (hc0 : 0 ≤ c.left) (hd0 : 0 ≤ d.left) (hcK : c.right < K) (hdK : d.right < K)
    (hcM : c.level m < M) (hdM : d.level m < M)
    (i j : Fin 3) (hi : c.slotAllowed i) (hj : d.slotAllowed j)
    (hp : c.slotPosition i = d.slotPosition j) :
    (c.reflected K).angularKey K m (c.reflectedSlot i) <
      (d.reflected K).angularKey K m (d.reflectedSlot j) ↔
      c.slotX M m i < d.slotX M m j := by
  have ci := reflected_slot K M m i hi
  have dj := reflected_slot K M m j hj
  have h := angularKey_order (K := K) (reflected_valid hc) (reflected_valid hd)
    (by dsimp [reflected]; omega) (by dsimp [reflected]; omega)
    (by dsimp [reflected]; omega) (by dsimp [reflected]; omega)
    (by simpa only [reflected_level] using hcM) (by simpa only [reflected_level] using hdM)
    (c.reflectedSlot i) (d.reflectedSlot j) ci.1 dj.1
    (by rw [ci.2.1,dj.2.1,hp])
  rw [ci.2.2,dj.2.2] at h
  exact h.trans (by omega)

#print axioms angularKey_order
#print axioms reflected_slot
#print axioms reflected_angularKey_order

end CPGBookCoordinates.Clause
