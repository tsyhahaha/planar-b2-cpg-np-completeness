import BookCoordinateOrder

/-! Universal separation of the clause bars and their vertical legs on one
page. The ink is the actual closed union of a horizontal bar and its two or
three legs. Cyclic variable-box routes and local-template assembly remain
separate obligations. -/

set_option autoImplicit false

namespace CPGBookCoordinates

structure Clause where
  left : Int
  mid : Int
  right : Int
  two : Bool
  index : Int

namespace Clause

def Valid (c : Clause) (m : Int) : Prop :=
  0 ≤ c.index ∧ c.index < m ∧ c.left < c.right ∧
    (c.two = false → c.left < c.mid ∧ c.mid < c.right)

def span (c : Clause) : Int := c.right-c.left
def level (c : Clause) (m : Int) : Int := height c.span c.two m c.index
def lx (c : Clause) (M m : Int) : Int := start M c.left (c.level m)
def rx (c : Clause) (M m : Int) : Int := finish M c.right (c.level m)
def mx (c : Clause) (M : Int) : Int := middle M c.mid

def Nested (c d : Clause) : Prop :=
  if d.two then d.left ≤ c.left ∧ c.right ≤ d.right
  else (d.left ≤ c.left ∧ c.right ≤ d.mid) ∨ (d.mid ≤ c.left ∧ c.right ≤ d.right)

def DisjointSpans (c d : Clause) : Prop := c.right ≤ d.left ∨ d.right ≤ c.left
def Laminar (c d : Clause) : Prop := c.Nested d ∨ d.Nested c ∨ c.DisjointSpans d

theorem nested_contained {c d : Clause} {m : Int} (hd : d.Valid m) (h : c.Nested d) :
    d.left ≤ c.left ∧ c.right ≤ d.right := by
  cases ht : d.two
  · have hv := hd.2.2.2 ht
    simp [Nested,ht] at h
    omega
  · simpa [Nested,ht] using h

theorem nested_span {c d : Clause} {m : Int} (hd : d.Valid m) (h : c.Nested d) :
    c.span ≤ d.span := by
  have := nested_contained hd h
  unfold span
  omega

theorem nested_equal_span {c d : Clause} {m : Int} (hd : d.Valid m)
    (h : c.Nested d) (hs : c.span = d.span) :
    d.two = true ∧ c.left = d.left ∧ c.right = d.right := by
  have hh := nested_contained hd h
  have eqs : c.left = d.left ∧ c.right = d.right := by unfold span at hs; omega
  refine ⟨?_,eqs⟩
  cases ht : d.two
  · have hv := hd.2.2.2 ht
    simp [Nested,ht] at h
    omega
  · rfl

theorem lower_nested_or_disjoint {c d : Clause} {m : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hh : c.level m < d.level m)
    (hl : c.Laminar d) : c.Nested d ∨ c.DisjointSpans d := by
  have hm : 0 ≤ m := by have := hc.1; have := hc.2.1; omega
  rcases hl with h | h | h
  · exact Or.inl h
  · have hs := nested_span hc h
    rcases lt_or_eq_of_le hs with hs | hs
    · have bad := span_order hs hm hd.1 hd.2.1 hc.1 hc.2.1 d.two c.two
      change d.level m < c.level m at bad
      omega
    · obtain ⟨ht,he1,he2⟩ := nested_equal_span hc h hs
      have dt : d.two = true := by
        cases dt : d.two
        · have bad := equal_span_three_below_two (a := c.span) hd.1 hd.2.1 hc.1 hc.2.1
          have hdlevel : d.level m = height c.span false m d.index := by simp [level,hs,dt]
          have hclevel : c.level m = height c.span true m c.index := by simp [level,ht]
          rw [hdlevel,hclevel] at hh
          omega
        · rfl
      left
      simp [Nested,dt,he1,he2]
  · exact Or.inr h

def Leg (c : Clause) (M m x : Int) : Prop :=
  x = c.lx M m ∨ x = c.rx M m ∨ (c.two = false ∧ x = c.mx M)

def Ink (c : Clause) (M m : Int) (p : Int × Int) : Prop :=
  c.lx M m ≤ p.1 ∧ p.1 ≤ c.rx M m ∧ 1 ≤ p.2 ∧ p.2 ≤ c.level m ∧
    (p.2 = c.level m ∨ c.Leg M m p.1)

theorem middle_order {c : Clause} {M m : Int} (hc : c.Valid m) (ht : c.two = false)
    (hm : 0 < M) (hh : 0 < c.level m) (hh' : c.level m < M) :
    c.lx M m < c.mx M ∧ c.mx M < c.rx M m := by
  have hv := hc.2.2.2 ht
  unfold lx mx rx start middle finish
  constructor <;> nlinarith

theorem nested_legs_outside {c d : Clause} {M m x : Int}
    (hd : d.Valid m) (hm : 0 < M)
    (hc0 : 0 < c.level m) (hcM : c.level m < M)
    (hd0 : 0 < d.level m) (hdM : d.level m < M)
    (hh : c.level m < d.level m) (hn : c.Nested d)
    (hleg : d.Leg M m x) : x < c.lx M m ∨ c.rx M m < x := by
  cases dt : d.two
  · have order := middle_order hd dt hm hd0 hdM
    simp [Nested,dt] at hn
    rcases hn with hn | hn
    · have left := pocket_left hm hn.1 hc0 hcM hd0 hdM hh true
      have right := pocket_right hm hn.2 hc0 hcM hd0 hdM hh false
      change d.lx M m < c.lx M m at left
      change c.rx M m < d.mx M at right
      rcases hleg with h | h | ⟨_,h⟩ <;> omega
    · have left := pocket_left hm hn.1 hc0 hcM hd0 hdM hh false
      have right := pocket_right hm hn.2 hc0 hcM hd0 hdM hh true
      change d.mx M < c.lx M m at left
      change c.rx M m < d.rx M m at right
      rcases hleg with h | h | ⟨_,h⟩ <;> omega
  · have hn' : d.left ≤ c.left ∧ c.right ≤ d.right := by simpa [Nested,dt] using hn
    have left := pocket_left hm hn'.1 hc0 hcM hd0 hdM hh true
    have right := pocket_right hm hn'.2 hc0 hcM hd0 hdM hh true
    change d.lx M m < c.lx M m at left
    change c.rx M m < d.rx M m at right
    rcases hleg with h | h | ⟨h,_⟩ <;> simp_all

theorem lower_ink_disjoint {c d : Clause} {M m : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hm : 0 < M)
    (hc0 : 0 < c.level m) (hcM : c.level m < M)
    (hd0 : 0 < d.level m) (hdM : d.level m < M)
    (hh : c.level m < d.level m) (hl : c.Laminar d) (p : Int × Int) :
    ¬ (c.Ink M m p ∧ d.Ink M m p) := by
  rintro ⟨hci,hdi⟩
  rcases lower_nested_or_disjoint hc hd hh hl with hn | hsep
  · have hleg : d.Leg M m p.1 := by
      rcases hdi.2.2.2.2 with h | h
      · have hcy := hci.2.2.2.1
        omega
      · exact h
    have := nested_legs_outside hd hm hc0 hcM hd0 hdM hh hn hleg
    rcases hci with ⟨h1,h2,_⟩
    omega
  · rcases hsep with hs | hs
    · have h := span_separated hm hs hc0 hcM hd0 hdM
      change c.rx M m < d.lx M m at h
      have := hci.2.1; have := hdi.1; omega
    · have h := span_separated hm hs hd0 hdM hc0 hcM
      change d.rx M m < c.lx M m at h
      have := hdi.2.1; have := hci.1; omega

theorem ink_disjoint {c d : Clause} {M m : Int}
    (hc : c.Valid m) (hd : d.Valid m) (hm : 0 < M)
    (hc0 : 0 < c.level m) (hcM : c.level m < M)
    (hd0 : 0 < d.level m) (hdM : d.level m < M)
    (hne : c.index ≠ d.index) (hl : c.Laminar d) (p : Int × Int) :
    ¬ (c.Ink M m p ∧ d.Ink M m p) := by
  have hh : c.level m ≠ d.level m := by
    intro he
    have hmi : 0 ≤ m := by have := hc.1; have := hc.2.1; omega
    exact hne (height_injective_index hmi hc.1 hc.2.1 hd.1 hd.2.1 c.two d.two he)
  rcases lt_or_gt_of_ne hh with h | h
  · exact lower_ink_disjoint hc hd hm hc0 hcM hd0 hdM h hl p
  · have hl' : d.Laminar c := by
      rcases hl with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.symm h))
    exact fun hp => lower_ink_disjoint hd hc hm hd0 hdM hc0 hcM h hl' p ⟨hp.2,hp.1⟩

#print axioms lower_nested_or_disjoint
#print axioms nested_legs_outside
#print axioms ink_disjoint

end Clause
end CPGBookCoordinates
