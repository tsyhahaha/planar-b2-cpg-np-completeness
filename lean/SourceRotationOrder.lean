import SourceOccurrenceLists
import SortedOccurrenceList

/-! The complete geometric occurrence list consists of the reversed top
source list followed by the reversed bottom source list. Its cycle is thus
the reversed source cycle, with a possibly different starting position.
-/

set_option autoImplicit false
set_option quotPrecheck false

namespace CPGBookSource.Formula
open Complexity.SAT Complexity.Planar Complexity.Planar.Comb

variable {K : Nat} {f : CNF} (F : Formula K f)

theorem sourceGroup_key_sorted (hc : CombOK f) (s : Bool) (v : Nat) :
    (F.sourceGroup s v).Pairwise (fun a b => key f (combOccurrence f a).val < key f (combOccurrence f b).val) := by
  have h := group_sorted (s:=s) (v:=v) hc
  rw [←F.sourceGroup_map s v,List.pairwise_map] at h
  exact h

noncomputable def reversedPages (v : Nat) : List (Fin (occurrenceCount f)) :=
  (F.sourceGroup true v).reverse ++ (F.sourceGroup false (nK f-1-v)).reverse

theorem mem_reversedPages (v : Nat) (hv : v < nK f) (o : Fin (occurrenceCount f)) :
    o ∈ F.reversedPages v ↔ (occurrenceLiteral f o).var = v := by
  simpa only [reversedPages,sourceRotation,List.mem_append,List.mem_reverse] using
    F.mem_sourceRotation v hv o

variable (hlam : f.Pairwise fun c d => sideOf c = sideOf d → LamRaw (svars c) (svars d))
local notation "L" => (F.bookInput hlam).layout (scale K f.length)
local notation "gkey" => CPGGeometricOccurrenceOrder.key (L).lower (L).x

theorem sourceGroup_reverse_sorted (hc : CombOK f) (s : Bool) (v : Nat) (hv : v < nK f) :
    (F.sourceGroup s (opos f s v)).reverse.Pairwise (fun a b => gkey a < gkey b) := by
  rw [List.pairwise_reverse]
  apply (F.sourceGroup_key_sorted hc s (opos f s v)).imp_of_mem
  intro a b ha hb hk
  have ma := (F.mem_sourceGroup_at s v hv a).mp ha
  have mb := (F.mem_sourceGroup_at s v hv b).mp hb
  have hvar : F.satInput.source.var b=F.satInput.source.var a := by
    apply Fin.ext
    exact mb.2.trans ma.2.symm
  exact (F.actual_geometric_key_order hlam b a hvar (mb.1.trans ma.1.symm)).mpr hk

theorem reversedPages_sorted (hc : CombOK f) (v : Nat) (hv : v < nK f) :
    (F.reversedPages v).Pairwise (fun a b => gkey a < gkey b) := by
  have ht := F.sourceGroup_reverse_sorted hlam hc true v hv
  have hb := F.sourceGroup_reverse_sorted hlam hc false v hv
  simp only [opos,Bool.false_eq_true,ite_false,ite_true] at ht hb
  refine List.pairwise_append.mpr ⟨ht,hb,?_⟩
  intro a ha b hb
  have ma := (F.mem_sourceGroup_at true v hv a).mp (List.mem_reverse.mp ha)
  have mb := (F.mem_sourceGroup_at false v hv b).mp (List.mem_reverse.mp hb)
  have hau : (L).lower a=false := by
    change Bool.not (sideOf f[(occurrenceParts f a).1]) = false
    simp only [ma.1,Bool.not_true]
  have hbl : (L).lower b=true := by
    change Bool.not (sideOf f[(occurrenceParts f b).1]) = true
    simp only [mb.1,Bool.not_false]
  exact CPGGeometricOccurrenceOrder.across_pages hau hbl

theorem listing_eq_reversedPages (hc : CombOK f) (v : Fin K) (hv : v.val < nK f) :
    @CPGSortedOccurrences.listing _ _ _ (CPGGeometricOccurrenceOrder.order (L).lower (L).x) _
      F.satInput.source.var v = F.reversedPages v.val := by
  let : Std.Irrefl (fun a b => gkey a < gkey b) := ⟨fun _ => lt_irrefl _⟩
  let : Std.Antisymm (fun a b => gkey a < gkey b) :=
    ⟨fun _ _ hab hba => False.elim (lt_asymm hab hba)⟩
  have hs := @CPGSortedOccurrences.listing_sorted _ _ _
    (CPGGeometricOccurrenceOrder.order (L).lower (L).x) _ F.satInput.source.var v
  change List.Pairwise (fun a b => gkey a < gkey b) _ at hs
  apply hs.eq_of_mem_iff (F.reversedPages_sorted hlam hc v.val hv)
  intro o
  rw [@CPGSortedOccurrences.mem_listing _ _ _
    (CPGGeometricOccurrenceOrder.order (L).lower (L).x) _ F.satInput.source.var v o,
    F.mem_reversedPages v.val hv]
  exact Fin.ext_iff

#print axioms sourceGroup_reverse_sorted
#print axioms reversedPages_sorted
#print axioms listing_eq_reversedPages

end CPGBookSource.Formula
