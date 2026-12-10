import BookOriginalRoutes
import CycleVertexSeparation

/-! One family containing all original and implication incidences. Its index
is explicitly equivalent to the actual normalized SAT-core occurrence index;
all intersections and positive-length overlaps are controlled. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGBookOccurrenceLayout
open CPGCoordinateCertificate CPGSegmentDirections CPGVariableCyclePaths

abbrev Incidence (no : Nat) := Fin no ⊕ (Fin no × Bool)

namespace Incidence
variable {no : Nat}

def raw : Incidence no → Fin no × Fin 3
  | .inl o => (o,0)
  | .inr (o,b) => (o,if b then 2 else 1)

def ofRaw (r : Fin no × Fin 3) : Incidence no :=
  if r.2 = 0 then .inl r.1 else .inr (r.1,decide (r.2 = 2))

def rawEquiv : Incidence no ≃ (Fin no × Fin 3) where
  toFun := raw
  invFun := ofRaw
  left_inv e := by rcases e with o|⟨o,b⟩; rfl; cases b <;> rfl
  right_inv r := by rcases r with ⟨o,k⟩; fin_cases k <;> rfl

def index : Incidence no ≃ Fin (no*3) := rawEquiv.trans finProdFinEquiv

end Incidence

namespace Input
variable {nv nc no : Nat}

def incidencePath (S : Input nv nc no) (M : Int) : Incidence no → Path
  | .inl o => S.originalRoute M o
  | .inr (o,b) => (S.layout M).route M o b

def incidenceVariable (S : Input nv nc no) (M : Int) : Incidence no → Fin no
  | .inl o => o
  | .inr (o,b) => (S.layout M).chosen o b

def incidenceClause (S : Input nv nc no) : Incidence no → Fin nc ⊕ Fin no
  | .inl o => .inl (S.sat.source.clause o)
  | .inr (o,_) => .inr o

def clauseLocation (S : Input nv nc no) (M : Int) : (Fin nc ⊕ Fin no) → Int × Int
  | .inl c => S.originalPoint M c
  | .inr o => (S.layout M).clausePoint M o

theorem incidence_variable_matches (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.normalized M).var (Incidence.index e) = S.incidenceVariable M e := by
  change CPGSATNormalization.Input.rawVar (S.layout M).next
    (finProdFinEquiv.symm (finProdFinEquiv (Incidence.raw e))) = _
  rw [Equiv.symm_apply_apply]
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> rfl

theorem incidence_clause_matches (S : Input nv nc no) (M : Int) (e : Incidence no) :
    (S.normalized M).clause (Incidence.index e) = finSumFinEquiv (S.incidenceClause e) := by
  change finSumFinEquiv (S.sat.rawClause
    (finProdFinEquiv.symm (finProdFinEquiv (Incidence.raw e)))) = _
  rw [Equiv.symm_apply_apply]
  rcases e with o|⟨o,b⟩
  · rfl
  · cases b <;> rfl

theorem incidence_checked (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (e : Incidence no) :
    pathCheck (S.incidencePath M e) = true := by
  rcases e with o|⟨o,b⟩
  · exact S.original_check M o
  · exact (S.layout M).route_check hm (S.layout_bounded hm hlevels) (S.layout_distinct hm hlevels) o b

def IncidenceMeeting (S : Input nv nc no) (M : Int) (e f : Incidence no) (q : Int × Int) : Prop :=
  (S.incidenceVariable M e = S.incidenceVariable M f ∧
    q = (S.layout M).copyPoint (S.incidenceVariable M e)) ∨
  (S.incidenceClause e = S.incidenceClause f ∧ q = S.clauseLocation M (S.incidenceClause e))

theorem incidence_pair (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (e f : Incidence no) (hne : e ≠ f)
    (q : Int × Int) (he : Trace (S.incidencePath M e) q) (hf : Trace (S.incidencePath M f) q) :
    S.IncidenceMeeting M e f q := by
  rcases e with o|⟨o,b⟩ <;> rcases f with r|⟨r,c⟩
  · have h := S.original_pair hm hlevels o r (fun h => hne (congrArg Sum.inl h)) q he hf
    exact Or.inr ⟨congrArg Sum.inl h.1,h.2⟩
  · have h := S.original_collision_only_start hm hlevels r o c q hf he
    exact Or.inl h
  · have h := S.original_collision_only_start hm hlevels o r b q he hf
    exact Or.inl ⟨h.1.symm,h.2.trans (congrArg (S.layout M).copyPoint h.1)⟩
  · have h := (S.layout M).route_pair hm (S.layout_bounded hm hlevels) (S.layout_distinct hm hlevels)
      o r b c (fun h => hne (congrArg Sum.inr h)) q he hf
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Sum.inr h.1,h.2⟩

theorem cycle_original_no_overlap (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (o r : Fin no) (b : Bool)
    (s : Segment) (hs : s ∈ segments ((S.layout M).route M o b))
    (t : Segment) (ht : t ∈ segments (S.originalRoute M r)) : intersection s t ≠ .overlap := by
  intro hit
  obtain ⟨p,d,h1,h2⟩ := overlap_common_direction s t
    (pathCheck_axial ((S.layout M).route_check hm (S.layout_bounded hm hlevels)
      (S.layout_distinct hm hlevels) o b) s hs) (pathCheck_axial (S.original_check M r) t ht) hit
  have h1' := (Finset.mem_filter.mp h1).2
  have h2' := (Finset.mem_filter.mp h2).2
  have hp := (S.original_collision_only_start hm hlevels o r b p ⟨s,hs,h1'.1⟩ ⟨t,ht,h2'.1⟩).2
  have hp' := (S.original_collision_only_start hm hlevels o r b (step p d) ⟨s,hs,h1'.2⟩ ⟨t,ht,h2'.2⟩).2
  exact step_ne p d (hp'.trans hp.symm)

theorem incidence_no_overlap (S : Input nv nc no) {M : Int} (hm : 0 < M)
    (hlevels : ∀ c, (S.clause c).level nc < M) (e f : Incidence no) (hne : e ≠ f)
    (s : Segment) (hs : s ∈ segments (S.incidencePath M e))
    (t : Segment) (ht : t ∈ segments (S.incidencePath M f)) : intersection s t ≠ .overlap := by
  rcases e with o|⟨o,b⟩ <;> rcases f with r|⟨r,c⟩
  · exact S.original_no_overlap hm hlevels o r (fun h => hne (congrArg Sum.inl h)) s hs t ht
  · intro hit
    obtain ⟨p,d,h1,h2⟩ := overlap_common_direction s t
      (pathCheck_axial (S.original_check M o) s hs)
      (pathCheck_axial ((S.layout M).route_check hm (S.layout_bounded hm hlevels)
        (S.layout_distinct hm hlevels) r c) t ht) hit
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hp := (S.original_collision_only_start hm hlevels r o c p ⟨t,ht,h2'.1⟩ ⟨s,hs,h1'.1⟩).2
    have hp' := (S.original_collision_only_start hm hlevels r o c (step p d) ⟨t,ht,h2'.2⟩ ⟨s,hs,h1'.2⟩).2
    exact step_ne p d (hp'.trans hp.symm)
  · exact S.cycle_original_no_overlap hm hlevels o r b s hs t ht
  · exact (S.layout M).route_no_overlap hm (S.layout_bounded hm hlevels) (S.layout_distinct hm hlevels)
      o r b c (fun h => hne (congrArg Sum.inr h)) s hs t ht

#print axioms incidence_variable_matches
#print axioms incidence_clause_matches
#print axioms incidence_checked
#print axioms incidence_pair
#print axioms incidence_no_overlap

end Input
end CPGBookOccurrenceLayout
