import Mathlib.Tactic
import Complexity.Planar.GridTarget

/-! Every actual Grid spine position occurs in an actual clause. This includes
zero-width columns; the start/end clauses still cover their three positions.
The construction and bounds are those of the pinned upstream Grid formula. -/

set_option autoImplicit false

namespace CPGGridVariableCoverage
open Complexity Complexity.SAT Complexity.Planar Complexity.Planar.Grid

theorem cell_covers (bp bn : Bool) (i : Fin 10) :
    ∃ c ∈ cellT bp bn, ∃ l ∈ c.1, l.1=i.val := by
  cases bp <;> cases bn <;> fin_cases i <;> decide

theorem inst_member (o : Nat) (odd : Bool) {c : TCl} {l : Nat × Bool} (hl : l ∈ c.1) :
    (⟨o+l.1,l.2⟩ : Literal) ∈ inst o odd c := by
  unfold inst
  split
  · exact List.mem_map.mpr ⟨l,hl,rfl⟩
  · exact List.mem_reverse.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)

theorem column_covers (W j : Nat) (odd : Bool) (bits : Nat → Nat → Bool × Bool)
    (i : Nat) (hi : i < colLen W) :
    ∃ c ∈ column W j odd bits, ∃ l ∈ c, l.var=colBase W j+i := by
  by_cases h0 : i=0
  · refine ⟨[⟨colBase W j,true⟩,⟨colBase W j+1,false⟩],start_mem (by simp [startG]),
      ⟨colBase W j,true⟩,by simp,?_⟩
    simp [h0]
  · by_cases h1 : i=9*W+1
    · refine ⟨[⟨cellOff W j W,true⟩,⟨cellOff W j W+1,true⟩],end_mem (by simp [endG]),
        ⟨cellOff W j W,true⟩,by simp,?_⟩
      simp only [cellOff,h1]
      omega
    · by_cases h2 : i=9*W+2
      · refine ⟨[⟨cellOff W j W,true⟩,⟨cellOff W j W+1,true⟩],end_mem (by simp [endG]),
          ⟨cellOff W j W+1,true⟩,by simp,?_⟩
        simp only [cellOff,h2]
        omega
      · let idx := (i-1)/9
        have hi' : i ≤ 9*W := by unfold colLen at hi; omega
        have hidx : idx < W := by dsimp [idx]; omega
        let t : Fin 10 := ⟨(i-1)%9,by omega⟩
        obtain ⟨c,hc,l,hl,he⟩ := cell_covers (bits j (row W odd idx)).1 (bits j (row W odd idx)).2 t
        refine ⟨inst (cellOff W j idx) odd c,cell_mem hidx hc,
          ⟨cellOff W j idx+l.1,l.2⟩,inst_member _ _ hl,?_⟩
        change cellOff W j idx+l.1=colBase W j+i
        simp only [cellOff,idx] at *
        have ht : l.1=(i-1)%9 := he
        omega

theorem grid_covers (W m : Nat) (bits : Nat → Nat → Bool × Bool) (v : Nat)
    (hv : v < m * colLen W) : ∃ c ∈ gridCNF W m bits, ∃ l ∈ c, l.var=v := by
  have hpos : 0 < colLen W := by unfold colLen; omega
  have hj : v / colLen W < m := (Nat.div_lt_iff_lt_mul hpos).mpr hv
  obtain ⟨c,hc,l,hl,he⟩ := column_covers W (v / colLen W) (par (v / colLen W)) bits
    (v % colLen W) (Nat.mod_lt _ hpos)
  refine ⟨c,column_mem hj hc,l,hl,?_⟩
  rw [he,colBase]
  simpa only [Nat.mul_comm] using Nat.div_add_mod v (colLen W)

theorem actual_variable_covers (W m : Nat) (bits : Nat → Nat → Bool × Bool) (v : Nat)
    (hv : v < variableCount (gridCNF W m bits)) :
    ∃ c ∈ gridCNF W m bits, ∃ l ∈ c, l.var=v := by
  by_cases hm : m=0
  · subst m
    simp [gridCNF,variableCount] at hv
  · apply grid_covers W m bits v
    simpa only [grid_varCount (by omega : 1 ≤ m) bits,colLen] using hv

#print axioms column_covers
#print axioms grid_covers
#print axioms actual_variable_covers

end CPGGridVariableCoverage
