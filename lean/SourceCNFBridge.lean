import GridSourceBridge

/-! Computable Boolean occurrence bits for an arbitrary actual source CNF,
and exact satisfiability equivalence through Grid and occurrence splitting.
No promise of a nonempty formula or of satisfiability is made. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGSourceCNF
open Complexity.SAT Complexity.Planar.Grid

def clauseBits (c : Clause) (v : Nat) : Bool × Bool :=
  (decide ((⟨v,true⟩ : Literal) ∈ c),decide ((⟨v,false⟩ : Literal) ∈ c))

def bits (f : CNF) (j v : Nat) : Bool × Bool := clauseBits (f.getD j []) v

theorem bits_at (f : CNF) (j : Nat) (hj : j < f.length) (v : Nat) :
    bits f j v = clauseBits f[j] v := by
  simp [bits,List.getElem?_eq_getElem hj]

theorem clause_bits_iff (a : Assignment) (c : Clause) (v : Nat) :
    litSat (clauseBits c v).1 (clauseBits c v).2 (a v) = true ↔
      ∃ l ∈ c, l.var = v ∧ a l.var = l.positive := by
  constructor
  · intro h
    simp only [clauseBits,litSat,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hp,ha⟩|⟨hn,ha⟩
    · exact ⟨⟨v,true⟩,hp,rfl,ha⟩
    · exact ⟨⟨v,false⟩,hn,rfl,by simpa using ha⟩
  · rintro ⟨⟨w,b⟩,hl,hv,ha⟩
    change w = v at hv
    subst w
    cases b <;> simp_all [clauseBits,litSat]

theorem bits_satisfiable_iff (f : CNF) :
    (∃ a : Assignment, ∀ j, j < f.length → ∃ v, v < variableBound f ∧
      litSat (bits f j v).1 (bits f j v).2 (a v) = true) ↔ Satisfiable f := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨v,_,hv⟩ := ha j hj
    rw [bits_at f j hj v] at hv
    obtain ⟨l,hl,_,ha⟩ := (clause_bits_iff a f[j] v).mp hv
    apply List.any_eq_true.mpr
    refine ⟨l,he ▸ hl,?_⟩
    exact (CPGBookSource.literal_true_iff a l).mpr ha
  · rintro ⟨a,ha⟩
    refine ⟨a,fun j hj => ?_⟩
    have hc := List.all_eq_true.mp ha f[j] (List.getElem_mem hj)
    obtain ⟨l,hl,ha⟩ := List.any_eq_true.mp hc
    refine ⟨l.var,literal_lt_variableBound (List.getElem_mem hj) hl,?_⟩
    rw [bits_at f j hj l.var]
    apply (clause_bits_iff a f[j] l.var).mpr
    exact ⟨l,hl,rfl,(CPGBookSource.literal_true_iff a l).mp ha⟩

def normalized (f : CNF) := CPGGridSource.normalized (variableBound f) f.length (bits f)

theorem normalized_satisfiable_iff (f : CNF) :
    (normalized f).Satisfiable ↔ Satisfiable f :=
  (CPGGridSource.normalized_satisfiable_iff (variableBound f) f.length (bits f)).trans
    (bits_satisfiable_iff f)

theorem normalized_normal_form (f : CNF) : (normalized f).NormalForm :=
  CPGGridSource.normalized_normal_form (variableBound f) f.length (bits f)

#print axioms bits_satisfiable_iff
#print axioms normalized_satisfiable_iff
#print axioms normalized_normal_form

end CPGSourceCNF
