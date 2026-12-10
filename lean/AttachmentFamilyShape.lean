import AttachmentFamilyPlanarity

/-! Exact edges and support of the iterated attachment family. These facts
refer to the original core edges and the exact fixed F52 edge list. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace CPGAttachmentFamilyShape
open CPGAttachmentFamilyPlanarity CPGPlanarGraphRelabel CPGCoordinateCertificate

def Edge {V : Type} (es : List (V × V)) (x y : V) : Prop := (x,y) ∈ es ∨ (y,x) ∈ es

def Realizes {V : Type} (es : List (V × V)) (adj : V → V → Bool) : Prop :=
  ∀ x y, Edge es x y ↔ adj x y = true

theorem edge_symm {V : Type} (es : List (V × V)) (x y : V) : Edge es x y ↔ Edge es y x := or_comm

theorem edge_append {V : Type} (es fs : List (V × V)) (x y : V) :
    Edge (es ++ fs) x y ↔ Edge es x y ∨ Edge fs x y := by
  simp only [Edge,List.mem_append]
  tauto

variable {V A : Type}

theorem patch_core_core (root : A → V) (a : A) (x y : V) :
    ¬Edge (patchEdges root a) (Sum.inl x) (Sum.inl y) := by
  simp [Edge,patchEdges,List.mem_map]

theorem patch_core_gadget (root : A → V) (a b : A) (x : V) (n : Nat) :
    Edge (patchEdges root a) (Sum.inl x) (Sum.inr (b,n)) ↔ x = root a ∧ b = a ∧ n = 0 := by
  simp [Edge,patchEdges,List.mem_map]

theorem patch_gadget_gadget (root : A → V) (a b c : A) (m n : Nat) :
    Edge (patchEdges root a) (Sum.inr (b,m)) (Sum.inr (c,n)) ↔
      b = a ∧ c = a ∧ Edge gadgetEdges m n := by
  simp only [Edge,patchEdges,List.mem_cons,List.mem_map,Prod.exists,Prod.mk.injEq,
    Sum.inr.injEq,Sum.inr_ne_inl,false_and,false_or]
  constructor
  · rintro (⟨u,v,hu,⟨hb,hm⟩,⟨hc,hn⟩⟩|⟨u,v,hu,⟨hc,hn⟩,⟨hb,hm⟩⟩)
    · exact ⟨hb.symm,hc.symm,Or.inl (by simpa [hm,hn] using hu)⟩
    · exact ⟨hb.symm,hc.symm,Or.inr (by simpa [hm,hn] using hu)⟩
  · rintro ⟨rfl,rfl,h|h⟩
    · exact Or.inl ⟨m,n,h,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨n,m,h,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem family_core_core (es : List (V × V)) (root : A → V) (as : List A) (x y : V) :
    Edge (familyEdges es root as) (Sum.inl x) (Sum.inl y) ↔ Edge es x y := by
  induction as with
  | nil => simp [familyEdges,Edge,List.mem_map,Prod.exists]
  | cons a as ih => rw [familyEdges,edge_append,ih]; simp [patch_core_core]

theorem family_core_gadget (es : List (V × V)) (root : A → V) (as : List A) (x : V) (a : A) (n : Nat) :
    Edge (familyEdges es root as) (Sum.inl x) (Sum.inr (a,n)) ↔ a ∈ as ∧ x = root a ∧ n = 0 := by
  induction as with
  | nil => simp [familyEdges,Edge,List.mem_map,Prod.exists]
  | cons b bs ih =>
    rw [familyEdges,edge_append,ih,patch_core_gadget]
    by_cases h : a = b
    · subst a
      simp
    · simp [h]

theorem family_gadget_gadget (es : List (V × V)) (root : A → V) (as : List A)
    (a b : A) (m n : Nat) :
    Edge (familyEdges es root as) (Sum.inr (a,m)) (Sum.inr (b,n)) ↔
      a = b ∧ a ∈ as ∧ Edge gadgetEdges m n := by
  induction as with
  | nil => simp [familyEdges,Edge,List.mem_map,Prod.exists]
  | cons c cs ih =>
    rw [familyEdges,edge_append,ih,patch_gadget_gadget]
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c; simp
      · simp [hac]
    · have hnot : ¬(a = c ∧ b = c) := fun h => hab (h.1.trans h.2.symm)
      simp only [hab,false_and]
      tauto

theorem gadget_bounds (e : Nat × Nat) (he : e ∈ gadgetEdges) : e.1 < e.2 ∧ e.2 < 52 := by
  have h : gadgetEdges.all (fun e => decide (e.1 < e.2 ∧ e.2 < 52)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

theorem patch_support_bound (root : A → V) (a b : A) (n : Nat)
    (h : Used (patchEdges root a) (Sum.inr (b,n))) : n < 52 := by
  obtain ⟨e,he,hv⟩ := h
  rcases List.mem_cons.mp he with rfl|he
  · rcases hv with h|h
    · contradiction
    · have hn := congrArg Prod.snd (Sum.inr.inj h); omega
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have bound := gadget_bounds p hp
    rcases hv with h|h <;> have hn := congrArg Prod.snd (Sum.inr.inj h) <;> omega

theorem family_support_bound (es : List (V × V)) (root : A → V) (as : List A) (a : A) (n : Nat)
    (h : Used (familyEdges es root as) (Sum.inr (a,n))) : n < 52 := by
  induction as with
  | nil =>
    obtain ⟨v,_,hv⟩ := (used_map es Sum.inl (Sum.inr (a,n))).mp h
    contradiction
  | cons b bs ih =>
    rcases (used_append _ _ _).mp h with h|h
    · exact ih h
    · exact patch_support_bound root b a n h

#print axioms family_core_core
#print axioms family_core_gadget
#print axioms family_gadget_gadget
#print axioms family_support_bound

end CPGAttachmentFamilyShape
