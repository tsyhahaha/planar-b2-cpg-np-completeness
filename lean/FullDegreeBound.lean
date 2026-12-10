import CoreDegreeBound
import GadgetDegreeBound
import AttachedCoreSoundness

/-! Maximum degree ten for the actual augmented graph, independently of SAT
semantics and geometric representation. -/

set_option autoImplicit false

namespace CPGSATCore.Instance

variable {nv nc no : Nat} (I : Instance nv nc no)

theorem full_no_loop (x : I.FullVertex) : I.fullAdj x x = false := by
  have h : ∀ a : Fin 52, CPGGadget.adj a a = false := by decide
  cases x with
  | inl x => exact I.no_loop x
  | inr sa => simp [fullAdj,h]

theorem full_symmetric (x y : I.FullVertex) : I.fullAdj x y = I.fullAdj y x := by
  have h : ∀ a b : Fin 52, CPGGadget.adj a b = CPGGadget.adj b a := by decide
  cases x <;> cases y <;> simp [fullAdj,I.symmetric,h,eq_comm]

abbrev CoreNeighbor (x : I.Vertex) := {y : I.Vertex // I.adj x y = true}
abbrev FullNeighbor (x : I.FullVertex) := {y : I.FullVertex // I.fullAdj x y = true}
abbrev GadgetNeighbor (a : Fin 52) := {b : Fin 52 // CPGGadget.adj a b = true}

def atCoreMap (x : I.Vertex) : I.FullNeighbor (.inl x) → I.CoreNeighbor x ⊕ Unit
  | ⟨.inl y,h⟩ => .inl ⟨y,h⟩
  | ⟨.inr _,_⟩ => .inr ()

theorem atCoreMap_injective (x : I.Vertex) : Function.Injective (I.atCoreMap x) := by
  rintro ⟨y,hy⟩ ⟨z,hz⟩ he
  apply Subtype.ext
  cases y <;> cases z <;> simp only [atCoreMap,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,Subtype.mk.injEq] at he
  · exact congrArg Sum.inl (congrArg Subtype.val he)
  · next a b =>
      have hya : x = a.1.val ∧ a.2 = CPGGadget.root 0 := of_decide_eq_true hy
      have hzb : x = b.1.val ∧ b.2 = CPGGadget.root 0 := of_decide_eq_true hz
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (hya.1.symm.trans hzb.1))
        (hya.2.trans hzb.2.symm))

def atGadgetMap (s : I.Attachment) (a : Fin 52) :
    I.FullNeighbor (.inr (s,a)) → GadgetNeighbor a ⊕ Unit
  | ⟨.inl _,_⟩ => .inr ()
  | ⟨.inr (t,b),h⟩ => .inl ⟨b,by
      change (if s.val = t.val then CPGGadget.adj a b else false) = true at h
      split_ifs at h
      exact h⟩

theorem atGadgetMap_injective (s : I.Attachment) (a : Fin 52) :
    Function.Injective (I.atGadgetMap s a) := by
  rintro ⟨y,hy⟩ ⟨z,hz⟩ he
  apply Subtype.ext
  cases y <;> cases z <;> simp only [atGadgetMap,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,Subtype.mk.injEq] at he
  · next y z =>
      have hya : y = s.val ∧ a = CPGGadget.root 0 := of_decide_eq_true hy
      have hza : z = s.val ∧ a = CPGGadget.root 0 := of_decide_eq_true hz
      exact congrArg Sum.inl (hya.1.trans hza.1.symm)
  · next y z =>
      have hs : s.val = y.1.val := by
        change (if s.val = y.1.val then CPGGadget.adj a y.2 else false) = true at hy
        split_ifs at hy with h
        exact h
      have ht : s.val = z.1.val := by
        change (if s.val = z.1.val then CPGGadget.adj a z.2 else false) = true at hz
        split_ifs at hz with h
        exact h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (hs.symm.trans ht)) he)

theorem full_degree_le_ten (x : I.FullVertex) :
    (Finset.univ.filter (fun y => I.fullAdj x y = true)).card ≤ 10 := by
  rw [←Fintype.card_subtype]
  cases x with
  | inl x =>
      have h := Fintype.card_le_of_injective (I.atCoreMap x) (I.atCoreMap_injective x)
      have hc := I.core_degree_le_six x
      rw [←Fintype.card_subtype] at hc
      simp only [Fintype.card_sum,Fintype.card_unit] at h
      change Fintype.card (I.CoreNeighbor x) ≤ 6 at hc
      change Fintype.card (I.FullNeighbor (.inl x)) ≤ 10
      omega
  | inr sa =>
      rcases sa with ⟨s,a⟩
      have h := Fintype.card_le_of_injective (I.atGadgetMap s a)
        (I.atGadgetMap_injective s a)
      have hg := CPGGadget.degree_le_nine a
      rw [←Fintype.card_subtype] at hg
      simp only [Fintype.card_sum,Fintype.card_unit] at h
      change Fintype.card (GadgetNeighbor a) ≤ 9 at hg
      change Fintype.card (I.FullNeighbor (.inr (s,a))) ≤ 10
      omega

#print axioms full_degree_le_ten
#print axioms full_no_loop
#print axioms full_symmetric

end CPGSATCore.Instance
