import SourceRotationOrder

/-! Exact cyclic correspondence with the actual Comb rotation after filtering
the spine darts. This is an order theorem, not a theorem that deleting graph
edges preserves planarity. No lower bound on a variable fiber is assumed.
-/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGListCycleTransport
open Complexity.Planar

theorem prev_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (l : List A) (hn : l.Nodup) (f : A → B) (hf : Function.Injective f) (a : A) (ha : a ∈ l) :
    (l.map f).prev (f a) (List.mem_map.mpr ⟨a,ha,rfl⟩) = f (l.prev a ha) := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  have hi' : i < (l.map f).length := by simpa only [List.length_map] using hi
  have he : (l.map f)[i] = f l[i] := by simp only [List.getElem_map]
  have h := List.prev_getElem (l.map f) (hn.map hf) i hi'
  simp only [he] at h
  rw [h,List.prev_getElem l hn i hi]
  simp only [List.length_map,List.getElem_map]

theorem rprev_eq_prev (l : List Nat) (a : Nat) (ha : a ∈ l) : rprev l a = l.prev a ha := by
  have hp : 0 < l.length := List.length_pos_iff.mpr (List.ne_nil_of_mem ha)
  rw [rprev,getD_eq _ (Nat.mod_lt _ hp),List.prev_eq_getElem ha]
  have he : l.idxOf a+l.length-1 = l.idxOf a+(l.length-1) := by omega
  simp only [he]

end CPGListCycleTransport

namespace CPGBookSource.Formula
open Complexity.SAT Complexity.Planar Complexity.Planar.Comb

variable {K : Nat} {f : CNF} (F : Formula K f)

theorem sourceRotation_nodup (hc : CombOK f) (v : Nat) : (F.sourceRotation v).Nodup := by
  have h := (rot_nodup (v:=v) hc).filter (fun d => decide (d < 2*nM f))
  rw [←F.sourceRotation_eq_filtered v] at h
  exact List.Nodup.of_map _ h

variable (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
local notation "L" => (F.bookInput hlam).layout (scale K f.length)
local notation "gnext" => CPGGeometricOccurrenceOrder.next F.satInput.source.var (L).lower (L).x

theorem actual_next_eq_source_prev (hc : CombOK f) (v : Fin K) (hv : v.val < nK f)
    (o : Fin (occurrenceCount f)) (ho : F.satInput.source.var o=v) :
    gnext o = (F.sourceRotation v.val).prev o
      ((F.mem_sourceRotation v.val hv o).mpr (congrArg Fin.val ho)) := by
  have h := @CPGSortedOccurrences.listing_next _ _ _
    (CPGGeometricOccurrenceOrder.order (L).lower (L).x) _ F.satInput.source.var v o ho
  simp only [F.listing_eq_reversedPages hlam hc v hv] at h
  have hdec : @LinearOrder.toDecidableEq _ (CPGGeometricOccurrenceOrder.order (L).lower (L).x) =
      (inferInstance : DecidableEq (Fin (occurrenceCount f))) := Subsingleton.elim _ _
  have hs : (F.sourceRotation v.val).Nodup := F.sourceRotation_nodup hc v.val
  have hm : o ∈ F.sourceRotation v.val := (F.mem_sourceRotation v.val hv o).mpr (congrArg Fin.val ho)
  have hr : List.IsRotated (F.reversedPages v.val) (F.sourceRotation v.val).reverse := by
    simpa only [reversedPages,sourceRotation,List.reverse_append] using
      (List.isRotated_append (l:=(F.sourceGroup true v.val).reverse)
        (l':=(F.sourceGroup false (nK f-1-v.val)).reverse))
  have hp : o ∈ F.reversedPages v.val := (F.mem_reversedPages v.val hv o).mpr (congrArg Fin.val ho)
  have hn : (F.reversedPages v.val).Nodup := hr.nodup_iff.mpr (List.nodup_reverse.mpr hs)
  calc
    gnext o = @List.next _ (@LinearOrder.toDecidableEq _
      (CPGGeometricOccurrenceOrder.order (L).lower (L).x)) (F.reversedPages v.val) o hp := h.symm
    _ = (F.reversedPages v.val).next o hp :=
      congrArg (fun de : DecidableEq (Fin (occurrenceCount f)) =>
        @List.next _ de (F.reversedPages v.val) o hp) hdec
    _ = ((F.sourceRotation v.val).reverse).next o (List.mem_reverse.mpr hm) :=
      List.isRotated_next_eq hr hn hp
    _ = (F.sourceRotation v.val).prev o hm := List.next_reverse_eq_prev _ hs o hm

/-- The next actual occurrence is exactly the previous leg in the source's
rotation with its spine darts filtered out. -/
theorem actual_next_dart (hc : CombOK f) (o : Fin (occurrenceCount f)) :
    2*(combOccurrence f (gnext o)).val =
      rprev ((rot f (occurrenceLiteral f o).var).filter (fun d => decide (d < 2*nM f)))
        (2*(combOccurrence f o).val) := by
  let v := F.satInput.source.var o
  have hv : v.val < nK f := literal_nK_bound o
  have hm : o ∈ F.sourceRotation v.val := (F.mem_sourceRotation v.val hv o).mpr rfl
  have hd : Function.Injective (fun p : Fin (occurrenceCount f) => 2*(combOccurrence f p).val) := by
    intro a b hab
    change 2*(combOccurrence f a).val = 2*(combOccurrence f b).val at hab
    apply combOccurrence_injective f
    apply Fin.ext
    omega
  rw [F.actual_next_eq_source_prev hlam hc v hv o rfl]
  have h := CPGListCycleTransport.prev_map (F.sourceRotation v.val) (F.sourceRotation_nodup hc v.val)
    (fun p => 2*(combOccurrence f p).val) hd o hm
  rw [←CPGListCycleTransport.rprev_eq_prev] at h
  rw [F.sourceRotation_eq_filtered] at h
  exact h.symm

#print axioms CPGListCycleTransport.prev_map
#print axioms sourceRotation_nodup
#print axioms actual_next_eq_source_prev
#print axioms actual_next_dart

end CPGBookSource.Formula
