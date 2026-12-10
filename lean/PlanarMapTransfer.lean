import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic
import Complexity.Planar.Perm

/-! Transfer tools for expanding a rotation system. These lemmas do not assume
that a union of planar pieces is planar. They require explicit simulations of
old map steps and descent of every new dart to an old component. -/

set_option autoImplicit false

namespace CPGPlanarMapTransfer
open Complexity Complexity.Planar

def Reach {n : Nat} (G : Hypermap n) (x y : Fin n) : Prop :=
  ∃ k, G.linked k x y = true

theorem reach_refl {n : Nat} (G : Hypermap n) (x : Fin n) : Reach G x x :=
  ⟨0, Linked.linked_refl G 0 x⟩

theorem reach_step {n : Nat} (G : Hypermap n) {x y : Fin n}
    (h : Linked.Step G x y) : Reach G x y :=
  ⟨1, Linked.linked_step G (Linked.linked_refl G 0 x) h⟩

theorem reach_trans {n : Nat} (G : Hypermap n) {x y z : Fin n}
    (h : Reach G x y) (h' : Reach G y z) : Reach G x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k+l,Linked.linked_trans G hk hl⟩

theorem reach_symm {n : Nat} (G : Hypermap n) {x y : Fin n}
    (h : Reach G x y) : Reach G y x := by
  obtain ⟨k,hk⟩ := h
  exact hm_linked_symm G hk

theorem reach_simulation {n m : Nat} (G : Hypermap n) (H : Hypermap m)
    (i : Fin n → Fin m)
    (hstep : ∀ x y, Linked.Step G x y → Reach H (i x) (i y))
    {x y : Fin n} (h : Reach G x y) : Reach H (i x) (i y) := by
  obtain ⟨k,hk⟩ := h
  induction k generalizing y with
  | zero =>
    have := (Linked.linked_zero G x y).mp hk
    subst y
    exact reach_refl H _
  | succ k ih =>
    rcases (Linked.linked_succ G k x y).mp hk with h | ⟨z,hz,hs⟩
    · exact ih h
    · exact reach_trans H (ih hz) (hstep z y hs)

def ComponentRoot {n : Nat} (G : Hypermap n) (x : Fin n) : Bool :=
  (List.finRange n).all fun y => !G.linked n x y || Nat.ble x.val y.val

theorem not_component_root {n : Nat} (G : Hypermap n) {x : Fin n}
    (h : ComponentRoot G x = false) :
    ∃ y : Fin n, y.val < x.val ∧ Reach G x y := by
  by_contra hn
  have yes : ComponentRoot G x = true := by
    apply List.all_eq_true.mpr
    intro y _
    by_cases hy : G.linked n x y = true
    · have hxy : x.val ≤ y.val := by
        by_contra hlt
        exact hn ⟨y,by omega,⟨n,hy⟩⟩
      simp [hy,Nat.ble_eq.mpr hxy]
    · simp [hy]
  rw [h] at yes
  contradiction

/-- A prefix expansion cannot create components if old steps are simulated and
each added dart reaches a dart of the original map. No planar premise is used. -/
theorem componentCount_prefix_le {n k : Nat} (G : Hypermap n) (H : Hypermap (n+k))
    (hstep : ∀ x y, Linked.Step G x y →
      Reach H (Fin.castAdd k x) (Fin.castAdd k y))
    (hnew : ∀ x : Fin (n+k), n ≤ x.val →
      ∃ y : Fin n, Reach H x (Fin.castAdd k y)) :
    H.componentCount ≤ G.componentCount := by
  let root : Fin (n+k) → Bool := fun x =>
    if hx : x.val < n then ComponentRoot G ⟨x.val,hx⟩ else false
  have hcount : (List.finRange (n+k)).countP root = G.componentCount := by
    have hrange : List.finRange (n+k) =
        (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp only [List.getElem_finRange]
        apply Fin.ext
        by_cases hn : i < n
        · rw [List.getElem_append_left (by simpa using hn)]
          simp
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hn)]
          simp
          omega
    rw [hrange,List.countP_append,List.countP_map,List.countP_map]
    have left : (List.finRange n).countP (root ∘ Fin.castAdd k) = G.componentCount := by
      apply congrArg (fun p => (List.finRange n).countP p)
      funext x
      simp [root,ComponentRoot,x.isLt]
    have right : (List.finRange k).countP (root ∘ Fin.natAdd n) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x _
      simp [root]
    change (List.finRange n).countP (root ∘ Fin.castAdd k) +
      (List.finRange k).countP (root ∘ Fin.natAdd n) = _
    rw [left,right,Nat.add_zero]
  rw [←hcount]
  apply componentCount_le H root
  intro x hx
  by_cases hold : x.val < n
  · let old : Fin n := ⟨x.val,hold⟩
    have hr : ComponentRoot G old = false := by simpa [root,hold,old] using hx
    obtain ⟨y,hy,hr⟩ := not_component_root G hr
    refine ⟨Fin.castAdd k y,hy,?_⟩
    have hs := reach_simulation G H (Fin.castAdd k) hstep hr
    simpa [old,Reach] using hs
  · obtain ⟨y,hy⟩ := hnew x (by omega)
    exact ⟨Fin.castAdd k y,by have := y.isLt; simp; omega,hy⟩

#print axioms reach_simulation
#print axioms not_component_root
#print axioms componentCount_prefix_le

/-! Cycle lower bounds use invariant labels. Old cycles are represented by
their actual least darts, while explicitly supplied new cycles use the other
summand. This avoids assuming that visually distinct regions are faces. -/

theorem cycleCount_extend_ge {n m : Nat} {β : Type}
    (p : Fin n → Fin n) (hp : Function.Injective p) (q : Fin m → Fin m)
    (i : Fin n → Fin m) (label : Fin m → Sum (Fin n) β)
    (invariant : ∀ x, label (q x) = label x)
    (old_label : ∀ x, label (i x) = Sum.inl (cmin p x))
    (extra : List (Fin m)) (extra_distinct : (extra.map label).Nodup)
    (extra_new : ∀ x ∈ extra, ∃ y, label x = Sum.inr y) :
    cycleCount p + extra.length ≤ cycleCount q := by
  let roots := (List.finRange n).filter (CycleMin p)
  have roots_distinct : roots.Nodup := (List.nodup_finRange n).filter _
  have roots_label : (roots.map i).map label = roots.map Sum.inl := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro x hx
    have hmin : CycleMin p x = true := (List.mem_filter.mp hx).2
    rw [Function.comp_apply,old_label,(cmin_eq_iff hp x).mpr hmin]
  have hnd : (((roots.map i) ++ extra).map label).Nodup := by
    rw [List.map_append,roots_label,List.nodup_append]
    refine ⟨roots_distinct.map Sum.inl_injective,extra_distinct,?_⟩
    intro z hz w hw heq
    subst w
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hw
    obtain ⟨v,hv⟩ := extra_new y hy
    rw [hv] at he
    contradiction
  have bound := cycleCount_ge q label invariant ((roots.map i) ++ extra) hnd
  simpa only [roots,List.length_append,List.length_map,←List.countP_eq_length_filter,cycleCount_eq] using bound

#print axioms cycleCount_extend_ge

theorem graphEdge_cycleCount {n e : Nat} {p : Fin n → Fin n}
    (hsize : n = 2*e) (hp : IsGraphEdge p) : cycleCount p = e := by
  subst n
  exact Nat.le_antisymm (cycleCount_graphEdge_le hp) (cycleCount_graphEdge_ge hp)

#print axioms graphEdge_cycleCount

theorem graphEdge_involutive {n : Nat} {p : Fin n → Fin n} (hp : IsGraphEdge p) :
    Function.Involutive p := by
  intro x
  apply Fin.ext
  rcases graphEdge_val hp x with ⟨hx,hv⟩|⟨hx,hv⟩ <;>
    rcases graphEdge_val hp (p x) with ⟨hy,hw⟩|⟨hy,hw⟩ <;> omega

#print axioms graphEdge_involutive

end CPGPlanarMapTransfer
