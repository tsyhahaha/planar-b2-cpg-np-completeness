import BookClauseSeparation
import Complexity.Planar.CombIface

/-! Connect the source library's actual sorted clauses and LamRaw predicate
to the explicit separated clause bars. Uses the pinned audited source, not a
restatement of its laminarity condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookSource
open Complexity.Planar.Comb CPGBookCoordinates

def ofPositions (j : Nat) (p : List Nat) : CPGBookCoordinates.Clause :=
  match p with
  | [a,b] => ⟨a,0,b,true,j⟩
  | [a,b,c] => ⟨a,b,c,false,j⟩
  | _ => ⟨0,0,0,true,j⟩

theorem positions_cases {p : List Nat} (hp : p.length = 2 ∨ p.length = 3) :
    (∃ a b, p = [a,b]) ∨ (∃ a b c, p = [a,b,c]) := by
  rcases hp with hp|hp
  · match p, hp with
    | [a,b], _ => exact Or.inl ⟨a,b,rfl⟩
  · match p, hp with
    | [a,b,c], _ => exact Or.inr ⟨a,b,c,rfl⟩

theorem ofPositions_index {p : List Nat} (hp : p.length = 2 ∨ p.length = 3) (j : Nat) :
    (ofPositions j p).index = (j : Int) := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;> rfl

theorem ofPositions_valid {p : List Nat} (hp : p.length = 2 ∨ p.length = 3)
    (sorted : p.Pairwise (· < ·)) {j m : Nat} (hj : j < m) :
    (ofPositions j p).Valid m := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;>
    simp_all [ofPositions,Clause.Valid]

theorem ofPositions_span {p : List Nat} (hp : p.length = 2 ∨ p.length = 3)
    (sorted : p.Pairwise (· < ·)) {K : Nat} (bound : ∀ a ∈ p, a < K) (j : Nat) :
    1 ≤ (ofPositions j p).span ∧ (ofPositions j p).span < (K : Int) := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;>
    simp [ofPositions,Clause.span] at * <;> omega

theorem ofPositions_nested {p q : List Nat}
    (hp : p.length = 2 ∨ p.length = 3) (hq : q.length = 2 ∨ q.length = 3)
    (h : NestRaw p q) (i j : Nat) : (ofPositions i p).Nested (ofPositions j q) := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;>
    rcases positions_cases hq with ⟨d,e,rfl⟩|⟨d,e,f,rfl⟩ <;>
    obtain ⟨t,ht,h₁,h₂⟩ := h
  all_goals
    simp only [List.length_cons,List.length_nil] at ht
    have ht' : t < 2 := by omega
    interval_cases t <;> simp_all [ofPositions,Clause.Nested] <;> omega

theorem ofPositions_disjoint {p q : List Nat}
    (hp : p.length = 2 ∨ p.length = 3) (hq : q.length = 2 ∨ q.length = 3)
    (h : DisjRaw p q) (i j : Nat) : (ofPositions i p).DisjointSpans (ofPositions j q) := by
  rcases positions_cases hp with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩ <;>
    rcases positions_cases hq with ⟨d,e,rfl⟩|⟨d,e,f,rfl⟩ <;>
    simpa [DisjRaw,ofPositions,Clause.DisjointSpans] using h

theorem ofPositions_laminar {p q : List Nat}
    (hp : p.length = 2 ∨ p.length = 3) (hq : q.length = 2 ∨ q.length = 3)
    (h : LamRaw p q) (i j : Nat) : (ofPositions i p).Laminar (ofPositions j q) := by
  rcases h with h|h|h
  · exact Or.inl (ofPositions_nested hp hq h i j)
  · exact Or.inr (Or.inl (ofPositions_nested hq hp h j i))
  · exact Or.inr (Or.inr (ofPositions_disjoint hp hq h i j))

def sourceClause (j : Nat) (c : Complexity.SAT.Clause) : CPGBookCoordinates.Clause :=
  ofPositions j (svars c)

theorem svars_size {c : Complexity.SAT.Clause} (hc : c.length = 2 ∨ c.length = 3) :
    (svars c).length = 2 ∨ (svars c).length = 3 := by simpa only [svars_length] using hc

theorem source_valid {K m j : Nat} {c : Complexity.SAT.Clause}
    (hc : Shape K c) (hlen : c.length = 2 ∨ c.length = 3) (hj : j < m) :
    (sourceClause j c).Valid m := ofPositions_valid (svars_size hlen) (svars_sorted hc) hj

def scale (K m : Nat) : Int := ((K : Int)+1)*(2*m+2)+20

theorem source_level_bounds {K m j : Nat} {c : Complexity.SAT.Clause}
    (hc : Shape K c) (hlen : c.length = 2 ∨ c.length = 3) (hj : j < m) :
    0 < (sourceClause j c).level m ∧ (sourceClause j c).level m < scale K m := by
  have bound : ∀ a ∈ svars c, a < K := by
    intro a ha
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
    exact he ▸ svars_lt hc hi
  have span := ofPositions_span (svars_size hlen) (svars_sorted hc) bound j
  have hx := height_bounds span.1 span.2 (Int.natCast_nonneg m)
    (Int.natCast_nonneg j) (Int.ofNat_lt.mpr hj) (sourceClause j c).two
  have index := ofPositions_index (svars_size hlen) j
  change (sourceClause j c).index = (j : Int) at index
  simp only [Clause.level,index]
  exact ⟨lt_of_lt_of_le (by decide : (0 : Int) < 10) hx.1,hx.2⟩

theorem source_ink_disjoint {K m i j : Nat} {c d : Complexity.SAT.Clause}
    (hc : Shape K c) (hd : Shape K d)
    (hcl : c.length = 2 ∨ c.length = 3) (hdl : d.length = 2 ∨ d.length = 3)
    (hi : i < m) (hj : j < m) (hne : i ≠ j)
    (laminar : LamRaw (svars c) (svars d)) (p : Int × Int) :
    ¬ ((sourceClause i c).Ink (scale K m) m p ∧
       (sourceClause j d).Ink (scale K m) m p) := by
  have hc' := source_valid hc hcl hi
  have hd' := source_valid hd hdl hj
  have hcb := source_level_bounds hc hcl hi
  have hdb := source_level_bounds hd hdl hj
  have scale_pos : 0 < scale K m := by unfold scale; positivity
  apply Clause.ink_disjoint hc' hd' scale_pos hcb.1 hcb.2 hdb.1 hdb.2
  · change (ofPositions i (svars c)).index ≠ (ofPositions j (svars d)).index
    rw [ofPositions_index (svars_size hcl),ofPositions_index (svars_size hdl)]
    exact_mod_cast hne
  · exact ofPositions_laminar (svars_size hcl) (svars_size hdl) laminar i j

#print axioms ofPositions_laminar
#print axioms source_level_bounds
#print axioms source_ink_disjoint

end CPGBookSource
