import PositiveAttachment

/-! Simultaneous attachment along disjoint local supports. The support
separation premise will be discharged by the common coordinate scaling. -/

set_option autoImplicit false

namespace CPGAttachmentFamily

open CPGPolyline CPGSegmentDirections CPGPositiveAttachment

variable {V W S : Type} [DecidableEq V] [DecidableEq W] [DecidableEq S]

structure Family (R : IndexedDrawing V) (root : W) where
  target : S → V
  injective : Function.Injective target
  gadget : S → IndexedDrawing W
  place : ∀ i, Placement R (gadget i) (target i) root
  separated : ∀ i j, i ≠ j → ∀ p,
    (p ∈ (place i).stub.trace ∨ ∃ w, p ∈ ((gadget i).path w).piece.trace) →
    ¬(p ∈ (place j).stub.trace ∨ ∃ w, p ∈ ((gadget j).path w).piece.trace)

namespace Family

variable {R : IndexedDrawing V} {root : W} (F : Family (S := S) R root)

noncomputable def owner (u : V) : Option S := by
  classical
  exact if h : ∃ i, F.target i = u then some (Classical.choose h) else none

theorem owner_spec (u : V) (i : S) (hi : F.owner u = some i) : F.target i = u := by
  classical
  unfold owner at hi
  split_ifs at hi with h
  · have eq : Classical.choose h = i := Option.some.inj hi
    rw [←eq]
    exact Classical.choose_spec h

theorem owner_target (i : S) : F.owner (F.target i) = some i := by
  classical
  unfold owner
  have h : ∃ j, F.target j = F.target i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg some (F.injective (Classical.choose_spec h))

noncomputable def corePath (u : V) : GridPath :=
  match F.owner u with
  | none => R.path u
  | some i => (F.place i).extended

theorem core_trace (u : V) (p : Point) :
    p ∈ (F.corePath u).piece.trace ↔
      p ∈ (R.path u).piece.trace ∨ ∃ i, F.target i = u ∧ p ∈ (F.place i).stub.trace := by
  cases ho : F.owner u with
  | none =>
      simp only [corePath,ho]
      constructor
      · exact Or.inl
      · rintro (h|⟨i,hi,_⟩)
        · exact h
        · have hx := F.owner_target i
          rw [hi,ho] at hx
          contradiction
  | some i =>
      have target := F.owner_spec u i ho
      simp only [corePath,ho,Placement.extended,Piece.append]
      change (p ∈ (R.path (F.target i)).piece.trace ∨ p ∈ (F.place i).stub.trace) ↔ _
      have same : (R.path (F.target i)).piece.trace = (R.path u).piece.trace :=
        congrArg (fun x => (R.path x).piece.trace) target
      rw [same]
      constructor
      · rintro (h|h)
        · exact Or.inl h
        · exact Or.inr ⟨i,target,h⟩
      · rintro (h|⟨j,hj,hp⟩)
        · exact Or.inl h
        · have ji : j = i := F.injective (hj.trans target.symm)
          subst j
          exact Or.inr hp

theorem core_dirs (u : V) (p : Point) (d : Fin 4)
    (h : d ∈ (F.corePath u).piece.dirs p) :
    d ∈ (R.path u).piece.dirs p ∨ ∃ i, F.target i = u ∧ d ∈ (F.place i).stub.dirs p := by
  cases ho : F.owner u with
  | none => exact Or.inl (by simpa only [corePath,ho] using h)
  | some i =>
      have target := F.owner_spec u i ho
      simp only [corePath,ho,Placement.extended,Piece.append] at h
      rcases Finset.mem_union.mp h with h|h
      · exact Or.inl (by simpa only [target] using h)
      · exact Or.inr ⟨i,target,h⟩

theorem core_meeting (u w : V) (hne : u ≠ w) (p : Point) :
    (p ∈ (F.corePath u).piece.trace ∧ p ∈ (F.corePath w).piece.trace) ↔
      (p ∈ (R.path u).piece.trace ∧ p ∈ (R.path w).piece.trace) := by
  rw [F.core_trace,F.core_trace]
  constructor
  · rintro ⟨hu|⟨i,hi,hb⟩,hw|⟨j,hj,hc⟩⟩
    · exact ⟨hu,hw⟩
    · exact False.elim (hne (((F.place j).core_clear u p hc hu).1.trans hj))
    · exact False.elim (hne (hi.symm.trans ((F.place i).core_clear w p hb hw).1.symm))
    · have ij : i ≠ j := by intro h; subst j; exact hne (hi.symm.trans hj)
      exact False.elim (F.separated i j ij p (Or.inl hb) (Or.inl hc))
  · rintro ⟨hu,hw⟩; exact ⟨Or.inl hu,Or.inl hw⟩

theorem cross_meeting (u : V) (i : S) (w : W) (p : Point) :
    (p ∈ (F.corePath u).piece.trace ∧ p ∈ ((F.gadget i).path w).piece.trace) ↔
      (u = F.target i ∧ w = root ∧ p = (F.place i).tip) := by
  rw [F.core_trace]
  constructor
  · rintro ⟨hu|⟨j,hj,hb⟩,hw⟩
    · exact False.elim ((F.place i).separate u w p hu hw)
    · by_cases ji : j = i
      · subst j
        exact ⟨hj.symm,(F.place i).gadget_clear w p hb hw⟩
      · exact False.elim (F.separated j i ji p (Or.inl hb) (Or.inr ⟨w,hw⟩))
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Or.inr ⟨i,rfl,(F.place i).stub.finish_mem⟩,(F.place i).root_touch⟩

theorem old_endpoint (u : V) (p : Point)
    (avoid : ∀ i, F.target i = u → p ≠ (R.path u).piece.finish)
    (hp : ∃ b, p = (R.path u).endpoint b) : ∃ b, p = (F.corePath u).endpoint b := by
  cases ho : F.owner u with
  | none => simpa only [corePath,ho] using hp
  | some i =>
      have target := F.owner_spec u i ho
      obtain ⟨b,hb⟩ := hp
      cases b
      · refine ⟨false,?_⟩
        simpa [corePath,ho,Placement.extended,Piece.append,GridPath.endpoint,target] using hb
      · exact False.elim (avoid i target hb)

theorem core_touch (u w : V) (hne : u ≠ w) (p : Point)
    (hu : p ∈ (F.corePath u).piece.trace) (hw : p ∈ (F.corePath w).piece.trace) :
    (∃ b, p = (F.corePath u).endpoint b) ∨ (∃ b, p = (F.corePath w).endpoint b) := by
  have old := (F.core_meeting u w hne p).mp ⟨hu,hw⟩
  have au : ∀ i, F.target i = u → p ≠ (R.path u).piece.finish := by
    intro i hi hp
    have hs : p ∈ (F.place i).stub.trace := by rw [hp,←hi]; exact (F.place i).stub.start_mem
    exact hne (hi.symm.trans ((F.place i).core_clear w p hs old.2).1.symm)
  have aw : ∀ i, F.target i = w → p ≠ (R.path w).piece.finish := by
    intro i hi hp
    have hs : p ∈ (F.place i).stub.trace := by rw [hp,←hi]; exact (F.place i).stub.start_mem
    exact hne (((F.place i).core_clear u p hs old.1).1.trans hi)
  exact (R.touch_only u w hne p old.1 old.2).imp (F.old_endpoint u p au) (F.old_endpoint w p aw)

#print axioms core_meeting
#print axioms cross_meeting
#print axioms core_touch

theorem core_disjoint (u w : V) (hne : u ≠ w) (p : Point) :
    Disjoint ((F.corePath u).piece.dirs p) ((F.corePath w).piece.dirs p) := by
  apply Finset.disjoint_left.mpr
  intro d hu hw
  rcases F.core_dirs u p d hu with hu|⟨i,hi,hu⟩ <;>
    rcases F.core_dirs w p d hw with hw|⟨j,hj,hw⟩
  · exact Finset.disjoint_left.mp (R.edge_disjoint u w hne p) hu hw
  · have h1 := (R.path u).piece.support p d hu
    have h2 := (F.place j).stub.support p d hw
    exact hne (((F.place j).core_clear u p h2.1 h1.1).1.trans hj)
  · have h1 := (R.path w).piece.support p d hw
    have h2 := (F.place i).stub.support p d hu
    exact hne (hi.symm.trans ((F.place i).core_clear w p h2.1 h1.1).1.symm)
  · have ij : i ≠ j := by intro he; subst j; exact hne (hi.symm.trans hj)
    exact F.separated i j ij p (Or.inl ((F.place i).stub.support p d hu).1)
      (Or.inl ((F.place j).stub.support p d hw).1)

theorem cross_disjoint (u : V) (i : S) (w : W) (p : Point) :
    Disjoint ((F.corePath u).piece.dirs p) (((F.gadget i).path w).piece.dirs p) := by
  apply Finset.disjoint_left.mpr
  intro d hu hw
  rcases F.core_dirs u p d hu with hu|⟨j,hj,hu⟩
  · exact (F.place i).separate u w p ((R.path u).piece.support p d hu).1
      (((F.gadget i).path w).piece.support p d hw).1
  · by_cases ji : j = i
    · subst j
      have single : ∀ p, p ∈ (F.place i).stub.trace →
          p ∈ ((F.gadget i).path w).piece.trace → p = (F.place i).stub.finish :=
        fun p hp hq => ((F.place i).gadget_clear w p hp hq).2
      exact Finset.disjoint_left.mp
        (Piece.disjoint_at_join (F.place i).stub ((F.gadget i).path w).piece single p) hu hw
    · exact F.separated j i ji p (Or.inl ((F.place j).stub.support p d hu).1)
        (Or.inr ⟨w,(((F.gadget i).path w).piece.support p d hw).1⟩)

theorem copies_apart (i j : S) (hne : i ≠ j) (u w : W) (p : Point)
    (hu : p ∈ ((F.gadget i).path u).piece.trace) : p ∉ ((F.gadget j).path w).piece.trace :=
  fun hw => F.separated i j hne p (Or.inr ⟨u,hu⟩) (Or.inr ⟨w,hw⟩)

theorem cross_touch (u : V) (i : S) (w : W) (p : Point)
    (hu : p ∈ (F.corePath u).piece.trace) (hw : p ∈ ((F.gadget i).path w).piece.trace) :
    ∃ b, p = (F.corePath u).endpoint b := by
  obtain ⟨rfl,rfl,rfl⟩ := (F.cross_meeting u i w p).mp ⟨hu,hw⟩
  exact ⟨true,by simp [corePath,F.owner_target,Placement.extended,Piece.append,
    GridPath.endpoint,Placement.stub,segmentPiece]⟩

def graph : (V ⊕ (S × W)) → (V ⊕ (S × W)) → Bool
  | .inl u, .inl w => R.adj u w
  | .inr (i,u), .inr (j,w) => if i = j then (F.gadget i).adj u w else false
  | .inl u, .inr (i,w) => decide (u = F.target i ∧ w = root)
  | .inr (i,w), .inl u => decide (u = F.target i ∧ w = root)

noncomputable def drawing : IndexedDrawing (V ⊕ (S × W)) where
  path := Sum.elim F.corePath (fun iw => (F.gadget iw.1).path iw.2)
  adj := F.graph
  no_loop := by
    intro u
    cases u with
    | inl u => exact R.no_loop u
    | inr iw => simp [graph,(F.gadget iw.1).no_loop]
  adjacency := by
    intro u w hne
    cases u with
    | inl u =>
        cases w with
        | inl w =>
            have ne : u ≠ w := fun h => hne (congrArg Sum.inl h)
            exact (R.adjacency u w ne).trans
              (exists_congr (fun p => (F.core_meeting u w ne p).symm))
        | inr iw =>
            change decide (u = F.target iw.1 ∧ iw.2 = root) = true ↔ _
            simp only [decide_eq_true_eq,Sum.elim_inl,Sum.elim_inr]
            rw [show (∃ p, p ∈ (F.corePath u).piece.trace ∧ p ∈ ((F.gadget iw.1).path iw.2).piece.trace) ↔
              ∃ p, u = F.target iw.1 ∧ iw.2 = root ∧ p = (F.place iw.1).tip from
                exists_congr (F.cross_meeting u iw.1 iw.2)]
            simp
    | inr iu =>
        cases w with
        | inl w =>
            change decide (w = F.target iu.1 ∧ iu.2 = root) = true ↔ _
            simp only [decide_eq_true_eq,Sum.elim_inl,Sum.elim_inr]
            rw [show (∃ p, p ∈ ((F.gadget iu.1).path iu.2).piece.trace ∧ p ∈ (F.corePath w).piece.trace) ↔
              ∃ p, w = F.target iu.1 ∧ iu.2 = root ∧ p = (F.place iu.1).tip from
                exists_congr (fun p => and_comm.trans (F.cross_meeting w iu.1 iu.2 p))]
            simp
        | inr jw =>
            rcases iu with ⟨i,u⟩
            rcases jw with ⟨j,w⟩
            by_cases ij : i = j
            · subst j
              have ne : u ≠ w := by intro he; subst w; exact hne rfl
              simpa [graph] using (F.gadget i).adjacency u w ne
            · simp only [graph,if_neg ij,Bool.false_eq_true,false_iff,not_exists,not_and]
              exact fun p hp hq => F.copies_apart i j ij u w p hp hq
  edge_disjoint := by
    intro u w hne p
    cases u with
    | inl u =>
        cases w with
        | inl w => exact F.core_disjoint u w (fun h => hne (congrArg Sum.inl h)) p
        | inr iw => exact F.cross_disjoint u iw.1 iw.2 p
    | inr iu =>
        cases w with
        | inl w => exact (F.cross_disjoint w iu.1 iu.2 p).symm
        | inr jw =>
            rcases iu with ⟨i,u⟩
            rcases jw with ⟨j,w⟩
            by_cases ij : i = j
            · subst j
              exact (F.gadget i).edge_disjoint u w (by intro he; subst w; exact hne rfl) p
            · apply Finset.disjoint_left.mpr
              intro d hu hw
              exact F.copies_apart i j ij u w p (((F.gadget i).path u).piece.support p d hu).1
                (((F.gadget j).path w).piece.support p d hw).1
  touch_only := by
    intro u w hne p hu hw
    cases u with
    | inl u =>
        cases w with
        | inl w => exact F.core_touch u w (fun h => hne (congrArg Sum.inl h)) p hu hw
        | inr iw => exact Or.inl (F.cross_touch u iw.1 iw.2 p hu hw)
    | inr iu =>
        cases w with
        | inl w => exact Or.inr (F.cross_touch w iu.1 iu.2 p hw hu)
        | inr jw =>
            rcases iu with ⟨i,u⟩
            rcases jw with ⟨j,w⟩
            by_cases ij : i = j
            · subst j
              exact (F.gadget i).touch_only u w (by intro he; subst w; exact hne rfl) p hu hw
            · exact False.elim (F.copies_apart i j ij u w p hu hw)

theorem bend_bound (core : ∀ u, (R.path u).segments ≤ 3)
    (targets : ∀ i, (R.path (F.target i)).segments ≤ 2)
    (gadgets : ∀ i w, ((F.gadget i).path w).segments ≤ 3)
    (u : V ⊕ (S × W)) : (F.drawing.path u).segments ≤ 3 := by
  cases u with
  | inl u =>
      change (F.corePath u).segments ≤ 3
      cases ho : F.owner u with
      | none => simpa only [corePath,ho] using core u
      | some i => simpa only [corePath,ho,Placement.extended] using Nat.add_le_add_right (targets i) 1
  | inr iw => exact gadgets iw.1 iw.2

#print axioms drawing
#print axioms bend_bound

end Family
end CPGAttachmentFamily
