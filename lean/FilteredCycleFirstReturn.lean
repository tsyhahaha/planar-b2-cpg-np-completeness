import FirstReturnSegment
import Mathlib.Data.List.Cycle
import Complexity.Planar.Rot

/-! Filtering a duplicate-free cyclic list gives exactly the first return of
its old successor to kept elements, including a singleton filtered cycle. -/

set_option autoImplicit false

namespace CPGFilteredCycle
open Complexity Complexity.Planar CPGFirstReturn

theorem rnext_eq_next (l : List Nat) (x : Nat) (hx : x ∈ l) : rnext l x=l.next x hx := by
  have hp : 0 < l.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  rw [rnext,getD_eq _ (Nat.mod_lt _ hp),List.next_eq_getElem hx]

theorem rnext_rotated {l r : List Nat} (h : List.IsRotated l r) (hn : l.Nodup)
    {x : Nat} (hx : x ∈ l) : rnext l x=rnext r x := by
  rw [rnext_eq_next l x hx,rnext_eq_next r x (h.mem_iff.mp hx)]
  exact List.isRotated_next_eq h hn hx

theorem iterate_rotated {l r : List Nat} (h : List.IsRotated l r) (hn : l.Nodup)
    {x : Nat} (hx : x ∈ l) (k : Nat) : iterate (rnext l) k x=iterate (rnext r) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have he := rnext_rotated h hn hx
    simp only [iterate]
    rw [he]
    exact ih (by rw [←he]; exact rnext_mem hn hx)

theorem rnext_cons (x y : Nat) (xs : List Nat) : rnext (x::y::xs) x=y := by
  simp only [rnext,List.idxOf_cons_self,List.length_cons]
  rw [Nat.mod_eq_of_lt (by omega : 0+1 < xs.length+1+1)]
  simp

theorem iterate_head {x : Nat} {xs : List Nat} (hn : (x::xs).Nodup) (k : Nat) :
    iterate (rnext (x::xs)) k x=(x::xs)[k % (x::xs).length]'(Nat.mod_lt _ (by simp)) := by
  have h := iterate_rnext hn (p:=0) (by simp) k
  change iterate (rnext (x::xs)) k x=
    (x::xs)[(0+k) % (x::xs).length]'(Nat.mod_lt _ (by simp)) at h
  simpa only [Nat.zero_add] using h

theorem first_head (x : Nat) (xs : List Nat) (keep : Nat → Bool)
    (hn : (x::xs).Nodup) (hx : keep x=true) :
    First (rnext (x::xs)) (fun z => keep z=true) x (rnext ((x::xs).filter keep) x) := by
  rw [List.filter_cons_of_pos hx]
  cases ht : xs.filter keep with
  | nil =>
    have hf := List.filter_eq_nil_iff.mp ht
    simp only [rnext,List.idxOf_cons_self,List.length_singleton,Nat.mod_one,List.getD_cons_zero]
    refine ⟨xs.length+1,by omega,?_,?_⟩
    · rw [iterate_head hn]
      simp
    · intro k hk hkl
      cases k with
      | zero => omega
      | succ k =>
        simp only [iterate_head hn,
          Nat.mod_eq_of_lt (by simpa only [List.length_cons] using hkl : k+1 < (x::xs).length),
          List.getElem_cons_succ]
        exact hf _ (List.getElem_mem _)
  | cons y ys =>
    rw [rnext_cons]
    obtain ⟨as,bs,he,ha,_,_⟩ := List.filter_eq_cons_iff.mp ht
    subst xs
    refine ⟨as.length+1,by omega,?_,?_⟩
    · simp only [iterate_head hn,
        Nat.mod_eq_of_lt (by simp : as.length+1 < (x::(as ++ y::bs)).length),List.getElem_cons_succ]
      simp
    · intro k hk hkl
      cases k with
      | zero => omega
      | succ k =>
        simp only [iterate_head hn,
          Nat.mod_eq_of_lt (by simp; omega : k+1 < (x::(as ++ y::bs)).length),List.getElem_cons_succ,
          List.getElem_append_left (by omega : k < as.length)]
        exact ha _ (List.getElem_mem _)

theorem first_filter (l : List Nat) (keep : Nat → Bool) (hn : l.Nodup)
    (x : Nat) (hx : x ∈ l) (hk : keep x=true) :
    First (rnext l) (fun z => keep z=true) x (rnext (l.filter keep) x) := by
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem hx
  have hr : List.IsRotated (as ++ x::bs) (x::(bs ++ as)) := by
    simpa only [List.cons_append] using (List.isRotated_append (l:=as) (l':=x::bs))
  have hf : List.IsRotated ((as ++ x::bs).filter keep) ((x::(bs ++ as)).filter keep) := by
    simpa only [List.filter_append,List.filter_cons_of_pos hk,List.cons_append] using
      (List.isRotated_append (l:=as.filter keep) (l':=x::bs.filter keep))
  have hxf : x ∈ (as ++ x::bs).filter keep := List.mem_filter.mpr ⟨hx,hk⟩
  have he := rnext_rotated hf (hn.filter keep) hxf
  obtain ⟨k,hk',hh,ha⟩ := first_head x (bs ++ as) keep (hr.nodup_iff.mp hn) hk
  refine ⟨k,hk',?_,?_⟩
  · rw [iterate_rotated hr hn hx,he]
    exact hh
  · intro t ht htk
    rw [iterate_rotated hr hn hx]
    exact ha t ht htk

#print axioms iterate_rotated
#print axioms first_head
#print axioms first_filter

end CPGFilteredCycle
