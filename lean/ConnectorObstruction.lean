import PolylineGeometry
import Mathlib.Data.Fintype.Fin

/-! A seven-vertex induced path cannot have both terminal paths' endpoints
unavailable and one unavailable endpoint on every one of its five internal
paths. Six distinct edge contacts would require six distinct internal owners. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace CPGConnector

open CPGPolyline

abbrev Vertex := Fin 7
abbrev Edge := Fin 6
def left (i : Edge) : Vertex := ⟨i.val,by omega⟩
def right (i : Edge) : Vertex := ⟨i.val+1,by omega⟩
def adjacent (u v : Vertex) : Bool := decide (u.val+1 = v.val ∨ v.val+1 = u.val)

theorem edge_distinct : ∀ i : Edge, left i ≠ right i := by decide
theorem edge_adjacent : ∀ i : Edge, adjacent (left i) (right i) = true := by decide
theorem union_has_nonedge : ∀ i j : Edge, i ≠ j → ∃ u v : Vertex,
    u ≠ v ∧ adjacent u v = false ∧
    (u = left i ∨ u = right i ∨ u = left j ∨ u = right j) ∧
    (v = left i ∨ v = right i ∨ v = left j ∨ v = right j) := by decide

theorem impossible_exhausted_connector {n : Nat} (R : Representation n)
    (f : Vertex → Fin n) (inj : Function.Injective f)
    (shape : ∀ u v, R.adj (f u) (f v) = adjacent u v)
    (blocked : Vertex → Bool)
    (unavailable : ∀ r s : Vertex, r ≠ s → ∀ b,
      (r = 0 ∨ r = 6 ∨ b = blocked r) →
      (R.path (f r)).endpoint b ∉ (R.path (f s)).piece.trace) : False := by
  classical
  let contact (i : Edge) := R.contact (f (left i)) (f (right i))
  have edge (i : Edge) : R.adj (f (left i)) (f (right i)) = true := by
    rw [shape,edge_adjacent]
  have on_left (i : Edge) : contact i ∈ (R.path (f (left i))).piece.trace :=
    (R.contact_mem (edge i)).1
  have on_right (i : Edge) : contact i ∈ (R.path (f (right i))).piece.trace :=
    (R.contact_mem (edge i)).2
  have contact_injective : Function.Injective contact := by
    intro i j same
    by_contra ne
    obtain ⟨u,v,huv,nonedge,hu,hv⟩ := union_has_nonedge i j ne
    have on (w : Vertex)
        (hw : w = left i ∨ w = right i ∨ w = left j ∨ w = right j) :
        contact i ∈ (R.path (f w)).piece.trace := by
      rcases hw with h|h|h|h
      · simpa [h] using on_left i
      · simpa [h] using on_right i
      · simpa [h,same] using on_left j
      · simpa [h,same] using on_right j
    have yes := (R.adjacency (f u) (f v) (fun e => huv (inj e))).mpr
      ⟨_,on u hu,on v hv⟩
    rw [shape,nonedge] at yes
    contradiction
  have choices (i : Edge) : ∃ x : Vertex × Bool,
      (x.1 = left i ∨ x.1 = right i) ∧ contact i = (R.path (f x.1)).endpoint x.2 := by
    rcases R.touch_only _ _ (R.edge_ne (edge i)) _ (on_left i) (on_right i) with
      ⟨b,hb⟩|⟨b,hb⟩
    · exact ⟨(left i,b),Or.inl rfl,hb⟩
    · exact ⟨(right i,b),Or.inr rfl,hb⟩
  let selected (i : Edge) := Classical.choose (choices i)
  have selected_spec (i : Edge) := Classical.choose_spec (choices i)
  have usable (i : Edge) : (selected i).1 ≠ 0 ∧ (selected i).1 ≠ 6 ∧
      (selected i).2 ≠ blocked (selected i).1 := by
    have not_bad : ¬((selected i).1 = 0 ∨ (selected i).1 = 6 ∨
        (selected i).2 = blocked (selected i).1) := by
      intro bad
      have hit : contact i = (R.path (f (selected i).1)).endpoint (selected i).2 :=
        (selected_spec i).2
      rcases (selected_spec i).1 with hl|hr
      · change (selected i).1 = left i at hl
        have no := unavailable (left i) (right i) (edge_distinct i) (selected i).2
          (by simpa only [hl] using bad)
        have on := on_right i
        rw [hit,hl] at on
        exact no on
      · change (selected i).1 = right i at hr
        have no := unavailable (right i) (left i) (Ne.symm (edge_distinct i)) (selected i).2
          (by simpa only [hr] using bad)
        have on := on_left i
        rw [hit,hr] at on
        exact no on
    exact ⟨fun h => not_bad (Or.inl h),fun h => not_bad (Or.inr (Or.inl h)),
      fun h => not_bad (Or.inr (Or.inr h))⟩
  have bounds (i : Edge) : 0 < (selected i).1.val ∧ (selected i).1.val < 6 := by
    have h0 : (selected i).1.val ≠ 0 := fun e => (usable i).1 (Fin.ext e)
    have h6 : (selected i).1.val ≠ 6 := fun e => (usable i).2.1 (Fin.ext e)
    have bound := (selected i).1.isLt
    omega
  let owner (i : Edge) : Fin 5 := ⟨(selected i).1.val-1,by have h := bounds i; omega⟩
  have owner_injective : Function.Injective owner := by
    intro i j he
    have hv := congrArg Fin.val he
    have bi := bounds i
    have bj := bounds j
    change (selected i).1.val-1 = (selected j).1.val-1 at hv
    have roots : (selected i).1 = (selected j).1 := Fin.ext (by omega)
    have bits : (selected i).2 = (selected j).2 := by
      have a := (usable i).2.2
      have b := (usable j).2.2
      rw [← roots] at b
      have two_bits : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
      exact two_bits _ _ _ a b
    apply contact_injective
    calc
      contact i = (R.path (f (selected i).1)).endpoint (selected i).2 := (selected_spec i).2
      _ = (R.path (f (selected j).1)).endpoint (selected j).2 := by rw [roots,bits]
      _ = contact j := (selected_spec j).2.symm
  have card := Fintype.card_le_of_injective owner owner_injective
  simp at card

#print axioms impossible_exhausted_connector

end CPGConnector
