import CoordinateTransport
import Mathlib.Data.Finset.Sort

/-! Finite coordinate compression using an increasing *expansion* map.
The expansion extends the sorted original coordinates to all integers, so the
previous global transport theorem applies without the false assumption that a
global strictly increasing integer map can compress arbitrary gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CPGCoordinateCertificate

namespace IncreasingCoordinates

variable (F : IncreasingCoordinates)

theorem pairSafe_map_all (p q : Path) :
    pairSafe (F.path p) (F.path q) = pairSafe p q := by
  by_cases hp : p = []
  · simp [hp,path,pairSafe,segments]
  by_cases hq : q = []
  · apply Bool.eq_iff_iff.mpr
    simp [hq,path,pairSafe,segments,List.all_eq_true]
  exact F.pairSafe_map p q hp hq

theorem drawingCheck_map_eq (ps : List Path) (es : List (Nat × Nat)) :
    drawingCheck (ps.map F.path) es = drawingCheck ps es := by
  simp only [drawingCheck,List.all_map,Function.comp_def,F.pathCheck_map,
    List.length_map,F.path_getD,F.pairSafe_map_all,F.contact_map]

end IncreasingCoordinates

namespace CoordinateRank

def extend {k : Nat} (hk : 0 < k) (f : Fin k → Int) (z : Int) : Int :=
  if z < 0 then f ⟨0,hk⟩+z
  else if h : z < (k : Int) then f ⟨z.toNat,by omega⟩
  else f ⟨k-1,by omega⟩+z-(k-1 : Nat)

theorem extend_at {k : Nat} (hk : 0 < k) (f : Fin k → Int) (i : Fin k) :
    extend hk f (i.val : Int) = f i := by
  simp [extend,i.isLt]

theorem extend_strict {k : Nat} (hk : 0 < k) (f : Fin k → Int)
    (hf : StrictMono f) : StrictMono (extend hk f) := by
  intro a b hab
  have first_last : f ⟨0,hk⟩ ≤ f ⟨k-1,by omega⟩ := hf.monotone (by simp)
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · simp only [extend,if_pos ha,if_pos hb]
      omega
    · by_cases hb' : b < (k : Int)
      · have h := hf.monotone (show (⟨0,hk⟩ : Fin k) ≤ ⟨b.toNat,by omega⟩ by simp)
        simp only [extend,if_pos ha,if_neg hb,dif_pos hb']
        omega
      · simp only [extend,if_pos ha,if_neg hb,dif_neg hb']
        omega
  · have hb : ¬ b < 0 := by omega
    by_cases ha' : a < (k : Int)
    · by_cases hb' : b < (k : Int)
      · simp only [extend,if_neg ha,if_neg hb,dif_pos ha',dif_pos hb']
        apply hf
        change a.toNat < b.toNat
        omega
      · have h := hf.monotone (show (⟨a.toNat,by omega⟩ : Fin k) ≤ ⟨k-1,by omega⟩ by
          change a.toNat ≤ k-1
          omega)
        simp only [extend,if_neg ha,if_neg hb,dif_pos ha',dif_neg hb']
        omega
    · have hb' : ¬ b < (k : Int) := by omega
      simp only [extend,if_neg ha,if_neg hb,dif_neg ha',dif_neg hb']
      omega

def rank (s : Finset Int) (a : Int) : Int :=
  if h : a ∈ s then ((s.orderIsoOfFin rfl).symm ⟨a,h⟩).val else 0

def expand (s : Finset Int) (hs : s.Nonempty) : Int → Int :=
  extend (Finset.card_pos.mpr hs) (s.orderEmbOfFin rfl)

theorem expand_strict (s : Finset Int) (hs : s.Nonempty) : StrictMono (expand s hs) :=
  extend_strict _ _ (s.orderEmbOfFin rfl).strictMono

theorem expand_rank (s : Finset Int) (hs : s.Nonempty) (a : Int) (ha : a ∈ s) :
    expand s hs (rank s a) = a := by
  simp only [rank,dif_pos ha,expand,extend_at]
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)

theorem rank_bounds (s : Finset Int) (a : Int) (ha : a ∈ s) :
    0 ≤ rank s a ∧ rank s a < (s.card : Int) := by
  simp only [rank,dif_pos ha]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((s.orderIsoOfFin rfl).symm ⟨a,ha⟩).isLt⟩

def coordinates (ps : List Path) (axis : Point → Int) : Finset Int :=
  insert 0 (ps.flatten.map axis).toFinset

theorem coordinates_nonempty (ps : List Path) (axis : Point → Int) :
    (coordinates ps axis).Nonempty := ⟨0,Finset.mem_insert_self _ _⟩

theorem coordinate_mem (ps : List Path) (axis : Point → Int)
    (p : Path) (hp : p ∈ ps) (q : Point) (hq : q ∈ p) :
    axis q ∈ coordinates ps axis := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨q,List.mem_flatten.mpr ⟨p,hp,hq⟩,rfl⟩

def expansion (ps : List Path) : IncreasingCoordinates where
  x := expand (coordinates ps Prod.fst) (coordinates_nonempty _ _)
  y := expand (coordinates ps Prod.snd) (coordinates_nonempty _ _)
  x_strict := expand_strict _ _
  y_strict := expand_strict _ _

def compressPoint (ps : List Path) (q : Point) : Point :=
  (rank (coordinates ps Prod.fst) q.1,rank (coordinates ps Prod.snd) q.2)

def compress (ps : List Path) : List Path := ps.map (List.map (compressPoint ps))

theorem expansion_compressPoint (ps : List Path) (p : Path) (hp : p ∈ ps)
    (q : Point) (hq : q ∈ p) : (expansion ps).point (compressPoint ps q) = q := by
  apply Prod.ext
  · exact expand_rank _ (coordinates_nonempty _ _) _ (coordinate_mem ps Prod.fst p hp q hq)
  · exact expand_rank _ (coordinates_nonempty _ _) _ (coordinate_mem ps Prod.snd p hp q hq)

theorem expansion_compress (ps : List Path) : (compress ps).map (expansion ps).path = ps := by
  simp only [compress,List.map_map]
  conv_rhs => rw [← List.map_id ps]
  apply List.map_congr_left
  intro p hp
  change ((p.map (compressPoint ps)).map (expansion ps).point) = p
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  apply List.map_congr_left
  intro q hq
  exact expansion_compressPoint ps p hp q hq

theorem compress_check (ps : List Path) (es : List (Nat × Nat)) :
    drawingCheck (compress ps) es = drawingCheck ps es := by
  rw [← (expansion ps).drawingCheck_map_eq,expansion_compress]

theorem compress_length (ps : List Path) : (compress ps).length = ps.length := by
  simp [compress]

theorem coordinates_card (ps : List Path) (axis : Point → Int) :
    (coordinates ps axis).card ≤ ps.flatten.length+1 := by
  calc
    _ ≤ (ps.flatten.map axis).toFinset.card+1 := Finset.card_insert_le _ _
    _ ≤ (ps.flatten.map axis).length+1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
    _ = _ := by rw [List.length_map]

theorem flatten_length_bound {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : ps.flatten.length ≤ 4*ps.length := by
  have hp : ∀ p ∈ ps, p.length ≤ 4 := by
    intro p hp
    have hall := h
    simp only [drawingCheck,Bool.and_eq_true] at hall
    have hpath : pathCheck p = true := List.all_eq_true.mp hall.1 p hp
    simp only [pathCheck,Bool.and_eq_true,decide_eq_true_eq] at hpath
    exact hpath.1.1.2
  clear h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp' := hp p (by simp)
    have ih' := ih (fun q hq => hp q (by simp [hq]))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem compress_bounded {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : ∀ p ∈ compress ps, ∀ q ∈ p,
      0 ≤ q.1 ∧ q.1 ≤ 4*ps.length ∧ 0 ≤ q.2 ∧ q.2 ≤ 4*ps.length := by
  intro p hp q hq
  obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q₀,hq₀,rfl⟩ := List.mem_map.mp hq
  have hx := rank_bounds _ _ (coordinate_mem ps Prod.fst p₀ hp₀ q₀ hq₀)
  have hy := rank_bounds _ _ (coordinate_mem ps Prod.snd p₀ hp₀ q₀ hq₀)
  have hcx := coordinates_card ps Prod.fst
  have hcy := coordinates_card ps Prod.snd
  have hlen := flatten_length_bound h
  dsimp only [compressPoint]
  omega

theorem bounded_certificate {ps : List Path} {es : List (Nat × Nat)}
    (h : drawingCheck ps es = true) : ∃ qs : List Path,
      qs.length = ps.length ∧ drawingCheck qs es = true ∧
      ∀ p ∈ qs, ∀ q ∈ p,
        0 ≤ q.1 ∧ q.1 ≤ 4*ps.length ∧ 0 ≤ q.2 ∧ q.2 ≤ 4*ps.length :=
  ⟨compress ps,compress_length ps,(compress_check ps es).trans h,compress_bounded h⟩

#print axioms IncreasingCoordinates.drawingCheck_map_eq
#print axioms expand_strict
#print axioms expand_rank
#print axioms compress_check
#print axioms bounded_certificate

end CoordinateRank
end CPGCoordinateCertificate
