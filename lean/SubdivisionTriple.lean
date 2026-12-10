import SubdivisionState

/-! Three ordinary subdivisions along the same original dart. All original
endpoints except the chosen one are unchanged; the chosen endpoint becomes
the third fresh label, and the only new edges form the three-edge prefix. -/

set_option autoImplicit false

namespace CPGSubdivisionTriple
open Complexity Complexity.Planar CPGSubdivisionState

variable {V : Type} (S : State V) (a : Fin S.n) (ha : a≠S.map.node a)
    (w : Fin 3 → V) (hi : Function.Injective w) (hf : ∀ d i, S.label d≠w i)

noncomputable abbrev first : State V := S.subdivide a ha (w 0) (fun d => hf d 0)

include hi in
private theorem fresh_second (d : Fin (first S a ha w hf).n) :
    (first S a ha w hf).label d≠w 1 := by
  intro h
  rcases S.label_support a ha (w 0) (fun d => hf d 0) d with h0|⟨x,hx⟩
  · have hz : (0 : Fin 3)=1 := hi (h0.symm.trans h)
    exact (by decide : (0 : Fin 3)≠1) hz
  · exact hf x 1 (hx.trans h)

noncomputable abbrev second : State V :=
  (first S a ha w hf).subdivide (Fin.castAdd 2 a)
    (S.old_nonfixed a ha (w 0) (fun d => hf d 0) a ha)
    (w 1) (fresh_second S a ha w hi hf)

private theorem fresh_third (d : Fin (second S a ha w hi hf).n) :
    (second S a ha w hi hf).label d≠w 2 := by
  intro h
  rcases (first S a ha w hf).label_support _ _ (w 1) (fresh_second S a ha w hi hf) d with h1|⟨x,hx⟩
  · have hz : (1 : Fin 3)=2 := hi (h1.symm.trans h)
    exact (by decide : (1 : Fin 3)≠2) hz
  · rcases S.label_support a ha (w 0) (fun d => hf d 0) x with h0|⟨y,hy⟩
    · have hz : (0 : Fin 3)=2 := hi (h0.symm.trans (hx.trans h))
      exact (by decide : (0 : Fin 3)≠2) hz
    · exact hf y 2 (hy.trans (hx.trans h))

noncomputable abbrev third : State V :=
  (second S a ha w hi hf).subdivide (Fin.castAdd 2 (Fin.castAdd 2 a))
    ((first S a ha w hf).old_nonfixed _ _ (w 1) (fresh_second S a ha w hi hf) _
      (S.old_nonfixed a ha (w 0) (fun d => hf d 0) a ha))
    (w 2) (fresh_third S a ha w hi hf)

noncomputable def old (x : Fin S.n) : Fin (third S a ha w hi hf).n :=
  Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 2 x))

noncomputable def fresh (i : Fin 3) (y : Fin 2) : Fin (third S a ha w hi hf).n :=
  ![Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd S.n y)),
    Fin.castAdd 2 (Fin.natAdd (S.n+2) y),
    Fin.natAdd (S.n+2+2) y] i

def point (i : Fin 4) : V := ![S.label a,w 0,w 1,w 2] i

def ChainEdge (u v : V) : Prop := ∃ i : Fin 3,
  (point S a w (Fin.castSucc i)=u ∧ point S a w i.succ=v) ∨
  (point S a w i.succ=u ∧ point S a w (Fin.castSucc i)=v)

local notation "T" => third S a ha w hi hf
local notation "oldD" => old S a ha w hi hf
local notation "newD" => fresh S a ha w hi hf

private theorem old_ne_fresh {n : Nat} (x : Fin n) (y : Fin 2) : Fin.castAdd 2 x≠Fin.natAdd n y := by
  intro h
  have hh := congrArg Fin.val h
  have hx := x.isLt
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  omega

theorem old_injective : Function.Injective oldD := by
  intro x y h
  exact Fin.castAdd_inj.mp (Fin.castAdd_inj.mp (Fin.castAdd_inj.mp h))

theorem old_edge (x : Fin S.n) : (T).map.edge (oldD x)=oldD (S.map.edge x) := by
  unfold old
  erw [State.edge_old,State.edge_old,State.edge_old]

theorem old_label (x : Fin S.n) : (T).label (oldD x)=(if x=a then w 2 else S.label x) := by
  unfold old
  erw [State.label_old,State.label_old,State.label_old]
  change (if (Fin.castAdd 2 (Fin.castAdd 2 x) : Fin (S.n+2+2))=Fin.castAdd 2 (Fin.castAdd 2 a) then w 2
    else if (Fin.castAdd 2 x : Fin (S.n+2))=Fin.castAdd 2 a then w 1
    else if x=a then w 0 else S.label x)=(if x=a then w 2 else S.label x)
  simp only [Fin.castAdd_inj]
  by_cases hx : x=a <;> simp [hx]

theorem old_nonfixed (x : Fin S.n) (hx : x≠S.map.node x) : oldD x≠(T).map.node (oldD x) :=
  (second S a ha w hi hf).old_nonfixed _ _ _ _ _
    ((first S a ha w hf).old_nonfixed _ _ _ _ _
      (S.old_nonfixed a ha (w 0) (fun d => hf d 0) x hx))

theorem fresh_edge (i : Fin 3) (y : Fin 2) :
    (T).map.edge (newD i y)=newD i (if y=0 then 1 else 0) := by
  fin_cases i
  · change (T).map.edge (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd S.n y)))=_
    erw [State.edge_old,State.edge_old,State.edge_fresh]
    rfl
  · change (T).map.edge (Fin.castAdd 2 (Fin.natAdd (S.n+2) y))=_
    erw [State.edge_old,State.edge_fresh]
    rfl
  · change (T).map.edge (Fin.natAdd (S.n+2+2) y)=_
    erw [State.edge_fresh]
    rfl

theorem fresh_label (i : Fin 3) (y : Fin 2) :
    (T).label (newD i y)=
      (if y=0 then point S a w (Fin.castSucc i) else point S a w i.succ) := by
  fin_cases i
  · change (T).label (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd S.n y)))=
      (if y=0 then S.label a else w 0)
    erw [State.label_old]
    have h2 : Fin.castAdd 2 (Fin.natAdd S.n y)≠Fin.castAdd 2 (Fin.castAdd 2 a) :=
      fun h => old_ne_fresh a y (Fin.castAdd_inj.mp h).symm
    erw [if_neg h2,State.label_old,if_neg (Ne.symm (old_ne_fresh a y)),State.label_fresh]
  · change (T).label (Fin.castAdd 2 (Fin.natAdd (S.n+2) y))=
      (if y=0 then w 0 else w 1)
    erw [State.label_old,if_neg (Ne.symm (old_ne_fresh (Fin.castAdd 2 a) y)),State.label_fresh,
      State.label_old]
    erw [if_pos rfl]
  · change (T).label (Fin.natAdd (S.n+2+2) y)=(if y=0 then w 1 else w 2)
    erw [State.label_fresh,State.label_old,if_pos rfl]

theorem dart_cases (x : Fin (T).n) : (∃ d : Fin S.n, x=oldD d) ∨ ∃ i y, x=newD i y := by
  induction x using Fin.addCases with
  | right y => exact Or.inr ⟨2,y,rfl⟩
  | left x =>
    induction x using Fin.addCases with
    | right y => exact Or.inr ⟨1,y,rfl⟩
    | left x =>
      induction x using Fin.addCases with
      | right y => exact Or.inr ⟨0,y,rfl⟩
      | left x => exact Or.inl ⟨x,rfl⟩

theorem fresh_disjoint (i : Fin 3) (y : Fin 2) (x : Fin S.n) : newD i y≠oldD x := by
  fin_cases i
  · exact fun h => old_ne_fresh x y (Fin.castAdd_inj.mp (Fin.castAdd_inj.mp h)).symm
  · exact fun h => old_ne_fresh (Fin.castAdd 2 x) y (Fin.castAdd_inj.mp h).symm
  · exact fun h => old_ne_fresh (Fin.castAdd 2 (Fin.castAdd 2 x)) y h.symm

theorem label_support (x : Fin (T).n) :
    (∃ i : Fin 3, (T).label x=w i) ∨ ∃ d : Fin S.n, S.label d=(T).label x := by
  rcases (second S a ha w hi hf).label_support _ _ _ _ x with h2|⟨x,hx⟩
  · exact Or.inl ⟨2,h2⟩
  · rcases (first S a ha w hf).label_support _ _ _ _ x with h1|⟨y,hy⟩
    · exact Or.inl ⟨1,hx.symm.trans h1⟩
    · rcases S.label_support a ha (w 0) (fun d => hf d 0) y with h0|⟨z,hz⟩
      · exact Or.inl ⟨0,(hy.trans hx).symm.trans h0⟩
      · exact Or.inr ⟨z,hz.trans (hy.trans hx)⟩

theorem adj_iff (u v : V) : (T).Adj u v ↔
    (∃ x : Fin S.n, (if x=a then w 2 else S.label x)=u ∧
      (if S.map.edge x=a then w 2 else S.label (S.map.edge x))=v) ∨ ChainEdge S a w u v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    rcases dart_cases S a ha w hi hf x with ⟨x,rfl⟩|⟨i,y,rfl⟩
    · exact Or.inl ⟨x,by erw [old_label] at hu; exact hu,
        by erw [old_edge,old_label] at hv; exact hv⟩
    · right
      refine ⟨i,?_⟩
      rw [fresh_label] at hu
      rw [fresh_edge,fresh_label] at hv
      fin_cases y
      · exact Or.inl ⟨by simpa using hu,by simpa using hv⟩
      · exact Or.inr ⟨by simpa using hu,by simpa using hv⟩
  · rintro (⟨x,hu,hv⟩|⟨i,h⟩)
    · exact ⟨oldD x,by erw [old_label]; exact hu,
        by erw [old_edge,old_label]; exact hv⟩
    · rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact ⟨newD i 0,by erw [fresh_label]; simpa using hu,by erw [fresh_edge,fresh_label]; simpa using hv⟩
      · exact ⟨newD i 1,by erw [fresh_label]; simpa using hu,by erw [fresh_edge,fresh_label]; simpa using hv⟩

#print axioms third
#print axioms old_injective
#print axioms old_edge
#print axioms old_label
#print axioms old_nonfixed
#print axioms fresh_edge
#print axioms fresh_label
#print axioms dart_cases
#print axioms fresh_disjoint
#print axioms label_support
#print axioms adj_iff

end CPGSubdivisionTriple
