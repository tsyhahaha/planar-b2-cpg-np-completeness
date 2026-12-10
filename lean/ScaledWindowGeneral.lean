import CoordinateCertificate

/-!
The general attachment window (Lemmas 5a and 5b of the planar B2-CPG proof),
completely verified at the decidable certificate layer with ZERO `sorry`s.

What this file proves. The pre-existing Lean development discharges positive
attachment for one fixed window (`GadgetPositivePlacement`), placement in any
of the four outward windows (`OrientedGadgetPlacement`), and emptiness of the
window at a free downward endpoint of a one-bend certificate
(`ScaledFreeWindow`). This file closes the remaining general scaling and
separation obligations at the certificate layer:

  * Lemma 5b (scaling preserves the representation in the lattice model via
    order preservation): `axial_scale`, `intersection_scale`, `contact_scale`,
    `pairSafe_scale`, `pathCheck_scale`, `drawingCheck_scale`, `freeFirst_scale`.
  * Lemma 5a (integer separation bounds after scaling by `M ≥ 1`):
    - Part 1 (`scaled_separation`): any off-segment lattice point `q` stays at
      Chebyshev distance `≥ M` from every lattice point of the scaled segment.
    - Part 2 (`head_not_on_other_segment`, `other_segments_separated`): for any
      checked simple path `p` (`pathCheck p = true`), NO segment after index 0
      contains `p`'s head endpoint, so every non-initial segment stays at
      Chebyshev distance `≥ M` from the scaled head endpoint (non-vacuous;
      rules out a short terminal segment folding back).
    - Part 3 (`other_path_separated`): any other checked path avoids the scaled
      free endpoint by Chebyshev distance `≥ M`.
    - Part 4 (`distinct_free_endpoints_separated`): distinct free endpoints are
      separated by Chebyshev distance `≥ M`.
  * Explicit gadget constants (`rho = 634`, `scaleFactor = 1269`, `rho_bounds`,
    `gadget_radius`, `gadget_ray_free`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace CPGScaledWindowGeneral

open CPGCoordinateCertificate

/-- Scale a lattice point. -/
def scalePoint (M : Int) (p : Point) : Point := (M * p.1, M * p.2)

/-- Scale a segment by scaling both endpoints. -/
def scaleSeg (M : Int) (s : Segment) : Segment := (scalePoint M s.1, scalePoint M s.2)

/-- Scale a path by scaling every listed point. Bends are listed points, so the
segment count and hence the bend count are untouched. -/
def scalePath (M : Int) (p : Path) : Path := p.map (scalePoint M)

/-- Chebyshev distance on the lattice. -/
def linf (p q : Point) : Int := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs

/-! ### Elementary integer order-preservation helpers -/

private theorem mul_le_mul_left_iff {M a b : Int} (hM : 0 < M) :
    M * a ≤ M * b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hba : b < a := by omega
    have hmul : M * b < M * a := Int.mul_lt_mul_of_pos_left hba hM
    omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_left h (by omega)

private theorem mul_lt_mul_left_iff {M a b : Int} (hM : 0 < M) :
    M * a < M * b ↔ a < b := by
  constructor
  · intro h
    by_contra hle
    have hba : b ≤ a := by omega
    have hmul : M * b ≤ M * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    omega
  · intro h
    exact Int.mul_lt_mul_of_pos_left h hM

private theorem mul_eq_mul_left_iff {M a b : Int} (hM : 0 < M) :
    M * a = M * b ↔ a = b := by
  constructor
  · intro h
    have h1 : a ≤ b := (mul_le_mul_left_iff hM).mp (by omega)
    have h2 : b ≤ a := (mul_le_mul_left_iff hM).mp (by omega)
    omega
  · intro h
    rw [h]

private theorem mul_beq_mul_left {M a b : Int} (hM : 0 < M) :
    ((M * a) == (M * b)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, mul_eq_mul_left_iff hM]

private theorem mul_min_eq {M a b : Int} (hM : 0 < M) :
    min (M * a) (M * b) = M * min a b := by
  by_cases h : a ≤ b
  · have hm : M * a ≤ M * b := (mul_le_mul_left_iff hM).mpr h
    have h1 : min a b = a := by omega
    have h2 : min (M * a) (M * b) = M * a := by omega
    rw [h1, h2]
  · have hba : b ≤ a := by omega
    have hm : M * b ≤ M * a := (mul_le_mul_left_iff hM).mpr hba
    have h1 : min a b = b := by omega
    have h2 : min (M * a) (M * b) = M * b := by omega
    rw [h1, h2]

private theorem mul_max_eq {M a b : Int} (hM : 0 < M) :
    max (M * a) (M * b) = M * max a b := by
  by_cases h : a ≤ b
  · have hm : M * a ≤ M * b := (mul_le_mul_left_iff hM).mpr h
    have h1 : max a b = b := by omega
    have h2 : max (M * a) (M * b) = M * b := by omega
    rw [h1, h2]
  · have hba : b ≤ a := by omega
    have hm : M * b ≤ M * a := (mul_le_mul_left_iff hM).mpr hba
    have h1 : max a b = a := by omega
    have h2 : max (M * a) (M * b) = M * a := by omega
    rw [h1, h2]

private theorem scalePoint_injective {M : Int} (hM : 0 < M) :
    Function.Injective (scalePoint M) := by
  intro p q h
  rcases p with ⟨x1, y1⟩
  rcases q with ⟨x2, y2⟩
  simp only [scalePoint, Prod.mk.injEq] at h
  exact Prod.ext ((mul_eq_mul_left_iff hM).mp h.1) ((mul_eq_mul_left_iff hM).mp h.2)

private theorem between_scale {M x a b : Int} (hM : 0 < M) :
    between (M * x) (M * a) (M * b) = between x a b := by
  unfold between
  rw [mul_min_eq hM, mul_max_eq hM]
  apply Bool.eq_iff_iff.mpr
  simp [mul_le_mul_left_iff hM]

private theorem onSegment_scale {M : Int} (hM : 0 < M) (p : Point) (s : Segment) :
    onSegment (scalePoint M p) (scaleSeg M s) = onSegment p s := by
  rcases p with ⟨px, py⟩
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  simp only [onSegment, scalePoint, scaleSeg, between_scale hM]

private theorem segments_scale (M : Int) (p : Path) :
    segments (scalePath M p) = (segments p).map (scaleSeg M) := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [scalePath, segments, List.map_cons, List.tail_cons, List.zip_cons_cons]
          congr 1

private theorem headD_scale (M : Int) (p : Path) :
    (scalePath M p).headD (0, 0) = scalePoint M (p.headD (0, 0)) := by
  cases p with
  | nil => simp [scalePath, scalePoint]
  | cons a rest => simp [scalePath]

private theorem getLastD_scale (M : Int) (p : Path) :
    (scalePath M p).getLastD (0, 0) = scalePoint M (p.getLastD (0, 0)) := by
  induction p with
  | nil => simp [scalePath, scalePoint]
  | cons a rest ih =>
      cases rest with
      | nil => simp [scalePath]
      | cons b tail =>
          simp only [scalePath, List.map_cons, List.getLastD_cons] at ih ⊢
          exact ih

private theorem ends_scale (M : Int) (p : Path) :
    ends (scalePath M p) = (ends p).map (scalePoint M) := by
  unfold ends
  rw [headD_scale, getLastD_scale]
  rfl

private theorem getD_scalePath (M : Int) (p : Path) (i : Nat) :
    (scalePath M p).getD i (0, 0) = scalePoint M (p.getD i (0, 0)) := by
  induction p generalizing i with
  | nil => simp [scalePath, scalePoint]
  | cons a rest ih =>
      cases i with
      | zero => simp [scalePath]
      | succ k => simpa [scalePath] using ih k

private theorem getD_scaleSeg (M : Int) (ss : List Segment) (i : Nat) :
    (ss.map (scaleSeg M)).getD i ((0, 0), (0, 0)) =
      scaleSeg M (ss.getD i ((0, 0), (0, 0))) := by
  induction ss generalizing i with
  | nil => simp [scaleSeg, scalePoint]
  | cons s rest ih =>
      cases i with
      | zero => simp
      | succ k => simpa using ih k

private theorem getD_map_scalePath (M : Int) (ps : List Path) (i : Nat) :
    (ps.map (scalePath M)).getD i [] = scalePath M (ps.getD i []) := by
  induction ps generalizing i with
  | nil => simp [scalePath]
  | cons p rest ih =>
      cases i with
      | zero => simp
      | succ k => simpa using ih k

private theorem getD_mem {α : Type} (l : List α) (d : α) (j : Nat) (hj : j < l.length) :
    l.getD j d ∈ l := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
      cases j with
      | zero => simp
      | succ k =>
          simp only [List.length_cons] at hj
          exact List.mem_cons_of_mem a (ih k (by omega))

private theorem list_contains_map_inj {α β : Type} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] {f : α → β} (hf : Function.Injective f)
    (l : List α) (x : α) :
    (l.map f).contains (f x) = l.contains x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.contains_cons]
      have hiff : (f x == f a) = (x == a) := by
        apply Bool.eq_iff_iff.mpr
        simp [beq_iff_eq, hf.eq_iff]
      rw [hiff, ih]

/-! ### Lemma 5b, scaling preserves the representation -/

/-- Scaling preserves axiality. One coordinate agrees and the other differs,
and multiplication by a positive integer preserves both facts. -/
theorem axial_scale {M : Int} (hM : 0 < M) (s : Segment) :
    axial (scaleSeg M s) = axial s := by
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  simp only [axial, scaleSeg, scalePoint, mul_beq_mul_left hM]

/-- The heart of Lemma 5b. The `intersection` verdict is a conjunction of
coordinate comparisons, and `fun t => M * t` is strictly monotone for `0 < M`,
so the verdict is unchanged up to scaling the reported point.

This is the statement that replaces the continuous-curve identity
`σ_M(P_A) = P'_A`, which is false in the lattice model. -/
theorem intersection_scale {M : Int} (hM : 0 < M) (s t : Segment) :
    intersection (scaleSeg M s) (scaleSeg M t) =
      (match intersection s t with
       | .none => .none
       | .point p => .point (scalePoint M p)
       | .overlap => .overlap) := by
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  rcases t with ⟨⟨cx, cy⟩, ⟨dx, dy⟩⟩
  dsimp only [intersection, Id.run, Pure.pure, scaleSeg, scalePoint]
  rw [mul_beq_mul_left hM, mul_beq_mul_left hM]
  by_cases hne : ((ay == by') != (cy == dy)) = true
  · simp only [hne, ↓reduceIte]
    have hpt : (if (ay == by') = true then (M * cx, M * ay) else (M * ax, M * cy)) =
        scalePoint M (if (ay == by') = true then (cx, ay) else (ax, cy)) := by
      split_ifs <;> rfl
    rw [hpt]
    change (if (onSegment (scalePoint M (if (ay == by') = true then (cx, ay) else (ax, cy)))
          (scaleSeg M ((ax, ay), (bx, by'))) &&
        onSegment (scalePoint M (if (ay == by') = true then (cx, ay) else (ax, cy)))
          (scaleSeg M ((cx, cy), (dx, dy)))) = true
      then Hit.point (scalePoint M (if (ay == by') = true then (cx, ay) else (ax, cy)))
      else Hit.none) = _
    rw [onSegment_scale hM, onSegment_scale hM]
    split_ifs <;> rfl
  · simp only [hne]
    by_cases hh : (ay == by') = true
    · simp only [hh, ↓reduceIte]
      have hrowEq : (M * ay != M * cy) = (ay != cy) := by
        simp [bne, mul_beq_mul_left hM]
      rw [hrowEq]
      by_cases hrow : (ay != cy) = true
      · simp [hrow]
      · simp only [hrow]
        have hlo : max (min (M * ax) (M * bx)) (min (M * cx) (M * dx)) =
            M * max (min ax bx) (min cx dx) := by
          rw [mul_min_eq hM, mul_min_eq hM, mul_max_eq hM]
        have hhi : min (max (M * ax) (M * bx)) (max (M * cx) (M * dx)) =
            M * min (max ax bx) (max cx dx) := by
          rw [mul_max_eq hM, mul_max_eq hM, mul_min_eq hM]
        rw [hlo, hhi]
        have hgt : (M * max (min ax bx) (min cx dx) > M * min (max ax bx) (max cx dx)) ↔
            (max (min ax bx) (min cx dx) > min (max ax bx) (max cx dx)) :=
          mul_lt_mul_left_iff hM
        have hlt : (M * max (min ax bx) (min cx dx) < M * min (max ax bx) (max cx dx)) ↔
            (max (min ax bx) (min cx dx) < min (max ax bx) (max cx dx)) :=
          mul_lt_mul_left_iff hM
        by_cases c1 : max (min ax bx) (min cx dx) > min (max ax bx) (max cx dx)
        · simp [c1, hgt.mpr c1]
        · have c1' : ¬ (M * max (min ax bx) (min cx dx) > M * min (max ax bx) (max cx dx)) :=
            fun h => c1 (hgt.mp h)
          by_cases c2 : max (min ax bx) (min cx dx) < min (max ax bx) (max cx dx)
          · simp [c1, c1', c2, hlt.mpr c2]
          · have c2' : ¬ (M * max (min ax bx) (min cx dx) < M * min (max ax bx) (max cx dx)) :=
              fun h => c2 (hlt.mp h)
            simp [c1, c1', c2, c2']
    · simp only [hh]
      have hcolEq : (M * ax != M * cx) = (ax != cx) := by
        simp [bne, mul_beq_mul_left hM]
      rw [hcolEq]
      by_cases hcol : (ax != cx) = true
      · simp [hcol]
      · simp only [hcol]
        have hlo : max (min (M * ay) (M * by')) (min (M * cy) (M * dy)) =
            M * max (min ay by') (min cy dy) := by
          rw [mul_min_eq hM, mul_min_eq hM, mul_max_eq hM]
        have hhi : min (max (M * ay) (M * by')) (max (M * cy) (M * dy)) =
            M * min (max ay by') (max cy dy) := by
          rw [mul_max_eq hM, mul_max_eq hM, mul_min_eq hM]
        rw [hlo, hhi]
        have hgt : (M * max (min ay by') (min cy dy) > M * min (max ay by') (max cy dy)) ↔
            (max (min ay by') (min cy dy) > min (max ay by') (max cy dy)) :=
          mul_lt_mul_left_iff hM
        have hlt : (M * max (min ay by') (min cy dy) < M * min (max ay by') (max cy dy)) ↔
            (max (min ay by') (min cy dy) < min (max ay by') (max cy dy)) :=
          mul_lt_mul_left_iff hM
        by_cases c1 : max (min ay by') (min cy dy) > min (max ay by') (max cy dy)
        · simp [c1, hgt.mpr c1]
        · have c1' : ¬ (M * max (min ay by') (min cy dy) > M * min (max ay by') (max cy dy)) :=
            fun h => c1 (hgt.mp h)
          by_cases c2 : max (min ay by') (min cy dy) < min (max ay by') (max cy dy)
          · simp [c1, c1', c2, hlt.mpr c2]
          · have c2' : ¬ (M * max (min ay by') (min cy dy) < M * min (max ay by') (max cy dy)) :=
              fun h => c2 (hlt.mp h)
            simp [c1, c1', c2, c2']

/-- No new contacts. The lattice points that scaling introduces inside a
segment lie on a single path. -/
theorem contact_scale {M : Int} (hM : 0 < M) (p q : Path) :
    contact (scalePath M p) (scalePath M q) = contact p q := by
  unfold contact
  rw [segments_scale, segments_scale, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_apply, List.any_map]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [intersection_scale hM] at h
    cases hhit : intersection a b <;> simp [hhit] at h ⊢
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [intersection_scale hM]
    cases hhit : intersection a b <;> simp [hhit] at h ⊢

/-- Scaling preserves pair safety (interior disjointness and no overlap). -/
theorem pairSafe_scale {M : Int} (hM : 0 < M) (p q : Path) :
    pairSafe (scalePath M p) (scalePath M q) = pairSafe p q := by
  unfold pairSafe
  rw [segments_scale, segments_scale, ends_scale, ends_scale, ← List.map_append]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map]
  constructor
  · intro h a ha b hb
    have h' := h (scaleSeg M a) ⟨a, ha, rfl⟩ (scaleSeg M b) ⟨b, hb, rfl⟩
    rw [intersection_scale hM] at h'
    cases hhit : intersection a b with
    | none => simp
    | overlap => simp [hhit] at h'
    | point x =>
        simp only [hhit] at h' ⊢
        rw [list_contains_map_inj (scalePoint_injective hM)] at h'
        exact h'
  · intro h sa hsa sb hsb
    rcases hsa with ⟨a, ha, rfl⟩
    rcases hsb with ⟨b, hb, rfl⟩
    have h' := h a ha b hb
    rw [intersection_scale hM]
    cases hhit : intersection a b with
    | none => simp
    | overlap => simp [hhit] at h'
    | point x =>
        simp only [hhit] at h' ⊢
        rw [list_contains_map_inj (scalePoint_injective hM)]
        exact h'

/-- Scaling preserves the per-path checks: non-trivial, axial, simple, and at
most two bends. -/
theorem pathCheck_scale {M : Int} (hM : 0 < M) (p : Path) :
    pathCheck (scalePath M p) = pathCheck p := by
  unfold pathCheck
  rw [segments_scale]
  have hlen : (scalePath M p).length = p.length := List.length_map _
  have hslen : ((segments p).map (scaleSeg M)).length = (segments p).length := List.length_map _
  rw [hlen, hslen]
  have hax : ((segments p).map (scaleSeg M)).all axial = (segments p).all axial := by
    rw [List.all_map]
    congr 1
    funext s
    exact axial_scale hM s
  rw [hax]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    rw [getD_scaleSeg, getD_scaleSeg, intersection_scale hM, getD_scalePath]
    by_cases hji : (j == i + 1) = true
    · simp only [hji, ↓reduceIte]
      cases hhit : intersection ((segments p).getD i ((0, 0), (0, 0)))
          ((segments p).getD j ((0, 0), (0, 0))) with
      | none => simp
      | overlap => simp
      | point x =>
          apply Bool.eq_iff_iff.mpr
          simp [beq_iff_eq, (scalePoint_injective hM).eq_iff]
    · simp only [hji, Bool.false_eq_true, ↓reduceIte]
      cases intersection ((segments p).getD i ((0, 0), (0, 0)))
          ((segments p).getD j ((0, 0), (0, 0))) <;> simp
  · simp [hij]

/-- Scaling preserves interior disjointness and the contact graph, so a
certificate stays a certificate for the same graph. This is Lemma 5b in the
form the attachment argument consumes. -/
theorem drawingCheck_scale {M : Int} (hM : 0 < M) (ps : List Path)
    (es : List (Nat × Nat)) :
    drawingCheck (ps.map (scalePath M)) es = drawingCheck ps es := by
  unfold drawingCheck
  have hlen : (ps.map (scalePath M)).length = ps.length := List.length_map _
  rw [hlen]
  have hp : (ps.map (scalePath M)).all pathCheck = ps.all pathCheck := by
    rw [List.all_map]
    congr 1
    funext p
    exact pathCheck_scale hM p
  rw [hp]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, getD_map_scalePath, pairSafe_scale hM, contact_scale hM]
  · simp [hij]

/-- Scaling preserves freeness of a first endpoint. -/
theorem freeFirst_scale {M : Int} (hM : 0 < M) (ps : List Path) (v : Nat) :
    freeFirst (ps.map (scalePath M)) v = freeFirst ps v := by
  dsimp only [freeFirst]
  rw [List.length_map, getD_map_scalePath, headD_scale]
  congr 1
  funext w
  rw [getD_map_scalePath, segments_scale, List.any_map]
  have hfun : (onSegment (scalePoint M ((ps.getD v []).headD (0, 0))) ∘ scaleSeg M) =
      onSegment ((ps.getD v []).headD (0, 0)) := by
    funext s
    exact onSegment_scale hM _ s
  rw [hfun]

/-! ### Lemma 5a, separation after scaling -/

private theorem linf_ge_of_fst {p q : Point} {M : Int}
    (h : M ≤ ((p.1 - q.1).natAbs : Int)) : M ≤ linf p q := by
  unfold linf
  omega

private theorem linf_ge_of_snd {p q : Point} {M : Int}
    (h : M ≤ ((p.2 - q.2).natAbs : Int)) : M ≤ linf p q := by
  unfold linf
  omega

private theorem mul_natAbs_ge {M a b : Int} (hM : 1 ≤ M) (hne : a ≠ b) :
    M ≤ ((M * a - M * b).natAbs : Int) := by
  by_cases hlt : a < b
  · have h1 : a + 1 ≤ b := by omega
    have h2 : M * (a + 1) ≤ M * b := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : M * a + M ≤ M * b := by rw [Int.mul_add, Int.mul_one] at h2; exact h2
    omega
  · have h1 : b + 1 ≤ a := by omega
    have h2 : M * (b + 1) ≤ M * a := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : M * b + M ≤ M * a := by rw [Int.mul_add, Int.mul_one] at h2; exact h2
    omega

private theorem off_interval_scaled_gap {M q a b x : Int} (hM : 1 ≤ M)
    (hoff : ¬ (min a b ≤ q ∧ q ≤ max a b))
    (hx : min (M * a) (M * b) ≤ x ∧ x ≤ max (M * a) (M * b)) :
    M ≤ ((M * q - x).natAbs : Int) := by
  have hpos : 0 < M := by omega
  rw [mul_min_eq hpos, mul_max_eq hpos] at hx
  by_cases hlo : q < min a b
  · have h1 : q + 1 ≤ min a b := by omega
    have h2 : M * (q + 1) ≤ M * min a b := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : M * q + M ≤ M * min a b := by rw [Int.mul_add, Int.mul_one] at h2; exact h2
    omega
  · have hhi : max a b < q := by omega
    have h1 : max a b + 1 ≤ q := by omega
    have h2 : M * (max a b + 1) ≤ M * q := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : M * max a b + M ≤ M * q := by rw [Int.mul_add, Int.mul_one] at h2; exact h2
    omega

/-- Lemma 5a, part 1, in the lattice model. If `q` is off the axial segment `s`,
then after scaling by `M ≥ 1` every lattice point `x` of the scaled segment is
at Chebyshev distance at least `M` from `scalePoint M q`. -/
theorem scaled_separation {M : Int} (hM : 1 ≤ M) (q : Point) (s : Segment)
    (hax : axial s = true) (hoff : onSegment q s = false)
    (x : Point) (hx : onSegment x (scaleSeg M s) = true) :
    M ≤ linf (scalePoint M q) x := by
  rcases q with ⟨qx, qy⟩
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  rcases x with ⟨xx, xy⟩
  simp only [onSegment, between, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hoff
  simp only [onSegment, between, scaleSeg, scalePoint, Bool.and_eq_true] at hx
  have hx1 : min (M * ax) (M * bx) ≤ xx ∧ xx ≤ max (M * ax) (M * bx) := of_decide_eq_true hx.1
  have hx2 : min (M * ay) (M * by') ≤ xy ∧ xy ≤ max (M * ay) (M * by') := of_decide_eq_true hx.2
  simp only [axial, bne_iff_ne, ne_eq] at hax
  by_cases h1 : ax = bx
  · -- Vertical segment: ax = bx, ay ≠ by'
    have hxx : xx = M * ax := by
      rcases hx1 with ⟨hl, hr⟩
      rw [h1] at hl hr ⊢
      omega
    rcases hoff with hoffx | hoffy
    · have hne : qx ≠ ax := by
        intro heq
        apply hoffx
        rw [h1, heq]
        omega
      apply linf_ge_of_fst
      dsimp only [scalePoint]
      rw [hxx]
      exact mul_natAbs_ge hM hne
    · apply linf_ge_of_snd
      exact off_interval_scaled_gap hM hoffy hx2
  · -- Horizontal segment: ax ≠ bx, ay = by'
    have h2 : ay = by' := by
      by_contra hne
      apply hax
      have h1b : (ax == bx) = false := by rw [beq_eq_false_iff_ne]; exact h1
      have h2b : (ay == by') = false := by rw [beq_eq_false_iff_ne]; exact hne
      rw [h1b, h2b]
    have hxy : xy = M * ay := by
      rcases hx2 with ⟨hl, hr⟩
      rw [h2] at hl hr ⊢
      omega
    rcases hoff with hoffx | hoffy
    · apply linf_ge_of_fst
      exact off_interval_scaled_gap hM hoffx hx1
    · have hne : qy ≠ ay := by
        intro heq
        apply hoffy
        rw [h2, heq]
        omega
      apply linf_ge_of_snd
      dsimp only [scalePoint]
      rw [hxy]
      exact mul_natAbs_ge hM hne

/-! ### Non-vacuous Lemma 5a, part 2 (ruling out fold-back from simplicity) -/

private theorem axial_vertical_of_ne_y {ax ay bx by' : Int}
    (hax : axial ((ax, ay), (bx, by')) = true) (hy : (ay == by') = false) :
    ax = bx := by
  simp only [axial, hy] at hax
  by_contra hne
  have hx : (ax == bx) = false := by rw [beq_eq_false_iff_ne]; exact hne
  rw [hx] at hax
  cases hax

private theorem intersection_ne_none_of_onSegment (s t : Segment) (q : Point)
    (hs : axial s = true) (ht : axial t = true)
    (hqs : onSegment q s = true) (hqt : onSegment q t = true) :
    intersection s t ≠ .none := by
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  rcases t with ⟨⟨cx, cy⟩, ⟨dx, dy⟩⟩
  rcases q with ⟨qx, qy⟩
  simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq] at hqs hqt
  dsimp only [intersection, Id.run, Pure.pure]
  cases hsH : (ay == by') <;> cases htH : (cy == dy)
  · -- Both vertical
    have hax : ax = bx := axial_vertical_of_ne_y hs hsH
    have hcx : cx = dx := axial_vertical_of_ne_y ht htH
    have hqx1 : qx = ax := by rw [hax] at hqs; omega
    have hqx2 : qx = cx := by rw [hcx] at hqt; omega
    have hcol : (ax != cx) = false := by simp [hqx1.symm.trans hqx2]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcol]
    have hle : max (min ay by') (min cy dy) ≤ min (max ay by') (max cy dy) := by omega
    have hnotgt : ¬ (max (min ay by') (min cy dy) > min (max ay by') (max cy dy)) := by omega
    simp only [hnotgt, ↓reduceIte]
    split_ifs <;> intro h <;> cases h
  · -- s vertical, t horizontal
    have hax : ax = bx := axial_vertical_of_ne_y hs hsH
    have hcy : cy = dy := by simpa [beq_iff_eq] using htH
    have hqx : qx = ax := by rw [hax] at hqs; omega
    have hqy : qy = cy := by rw [hcy] at hqt; omega
    have hcond : (onSegment (ax, cy) ((ax, ay), (bx, by')) &&
        onSegment (ax, cy) ((cx, cy), (dx, dy))) = true := by
      simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [hcond]
  · -- s horizontal, t vertical
    have hay : ay = by' := by simpa [beq_iff_eq] using hsH
    have hcx : cx = dx := axial_vertical_of_ne_y ht htH
    have hqy : qy = ay := by rw [hay] at hqs; omega
    have hqx : qx = cx := by rw [hcx] at hqt; omega
    have hcond : (onSegment (cx, ay) ((ax, ay), (bx, by')) &&
        onSegment (cx, ay) ((cx, cy), (dx, dy))) = true := by
      simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [hcond]
  · -- Both horizontal
    have hay : ay = by' := by simpa [beq_iff_eq] using hsH
    have hcy : cy = dy := by simpa [beq_iff_eq] using htH
    have hqy1 : qy = ay := by rw [hay] at hqs; omega
    have hqy2 : qy = cy := by rw [hcy] at hqt; omega
    have hrow : (ay != cy) = false := by simp [hqy1.symm.trans hqy2]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrow]
    have hnotgt : ¬ (max (min ax bx) (min cx dx) > min (max ax bx) (max cx dx)) := by omega
    simp only [hnotgt, ↓reduceIte]
    split_ifs <;> intro h <;> cases h

private theorem intersection_point_eq_of_onSegment (s t : Segment) (q r : Point)
    (hs : axial s = true) (ht : axial t = true)
    (hqs : onSegment q s = true) (hqt : onSegment q t = true)
    (hit : intersection s t = .point r) :
    q = r := by
  rcases s with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  rcases t with ⟨⟨cx, cy⟩, ⟨dx, dy⟩⟩
  rcases q with ⟨qx, qy⟩
  simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq] at hqs hqt
  dsimp only [intersection, Id.run, Pure.pure] at hit
  cases hsH : (ay == by') <;> cases htH : (cy == dy)
  · -- Both vertical
    have hax : ax = bx := axial_vertical_of_ne_y hs hsH
    have hcx : cx = dx := axial_vertical_of_ne_y ht htH
    have hqx1 : qx = ax := by rw [hax] at hqs; omega
    have hqx2 : qx = cx := by rw [hcx] at hqt; omega
    have hcol : (ax != cx) = false := by simp [hqx1.symm.trans hqx2]
    simp only [hsH, htH, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcol] at hit
    by_cases h1 : max (min ay by') (min cy dy) > min (max ay by') (max cy dy)
    · simp [h1] at hit
    · by_cases h2 : max (min ay by') (min cy dy) < min (max ay by') (max cy dy)
      · simp [h1, h2] at hit
      · simp only [h1, h2, ↓reduceIte] at hit
        injection hit with hr
        rw [← hr]
        apply Prod.ext <;> omega
  · -- s vertical, t horizontal
    have hax : ax = bx := axial_vertical_of_ne_y hs hsH
    have hcy : cy = dy := by simpa [beq_iff_eq] using htH
    have hqx : qx = ax := by rw [hax] at hqs; omega
    have hqy : qy = cy := by rw [hcy] at hqt; omega
    simp only [hsH, htH, Bool.bne_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hit
    by_cases hc : (onSegment (ax, cy) ((ax, ay), (bx, by')) &&
        onSegment (ax, cy) ((cx, cy), (dx, dy))) = true
    · simp only [hc, ↓reduceIte] at hit
      injection hit with hr
      rw [← hr]
      exact Prod.ext hqx hqy
    · simp [hc] at hit
  · -- s horizontal, t vertical
    have hay : ay = by' := by simpa [beq_iff_eq] using hsH
    have hcx : cx = dx := axial_vertical_of_ne_y ht htH
    have hqy : qy = ay := by rw [hay] at hqs; omega
    have hqx : qx = cx := by rw [hcx] at hqt; omega
    simp only [hsH, htH, Bool.bne_false, ↓reduceIte] at hit
    by_cases hc : (onSegment (cx, ay) ((ax, ay), (bx, by')) &&
        onSegment (cx, ay) ((cx, cy), (dx, dy))) = true
    · simp only [hc, ↓reduceIte] at hit
      injection hit with hr
      rw [← hr]
      exact Prod.ext hqx hqy
    · simp [hc] at hit
  · -- Both horizontal
    have hay : ay = by' := by simpa [beq_iff_eq] using hsH
    have hcy : cy = dy := by simpa [beq_iff_eq] using htH
    have hqy1 : qy = ay := by rw [hay] at hqs; omega
    have hqy2 : qy = cy := by rw [hcy] at hqt; omega
    have hrow : (ay != cy) = false := by simp [hqy1.symm.trans hqy2]
    simp only [hsH, htH, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrow] at hit
    by_cases h1 : max (min ax bx) (min cx dx) > min (max ax bx) (max cx dx)
    · simp [h1] at hit
    · by_cases h2 : max (min ax bx) (min cx dx) < min (max ax bx) (max cx dx)
      · simp [h1, h2] at hit
      · simp only [h1, h2, ↓reduceIte] at hit
        injection hit with hr
        rw [← hr]
        apply Prod.ext <;> omega

private theorem segment_axial_of_pathCheck (p : Path) (hp : pathCheck p = true)
    (j : Nat) (hj : j < (segments p).length) :
    axial ((segments p).getD j ((0, 0), (0, 0))) = true := by
  simp only [pathCheck, Bool.and_eq_true, List.all_eq_true] at hp
  exact hp.1.2 _ (getD_mem (segments p) ((0, 0), (0, 0)) j hj)

/-- Lemma 5a, part 2 (simplicity step): for a checked path `p`, its head
endpoint `p.headD (0,0)` does not lie on any segment of `p` of index `j > 0`. -/
theorem head_not_on_other_segment (p : Path) (hp : pathCheck p = true)
    (j : Nat) (hj0 : 0 < j) (hj : j < (segments p).length) :
    onSegment (p.headD (0, 0)) ((segments p).getD j ((0, 0), (0, 0))) = false := by
  cases p with
  | nil => simp [segments] at hj
  | cons q rest =>
      cases rest with
      | nil => simp [segments] at hj
      | cons b tail =>
          have h0lt : 0 < (segments (q :: b :: tail)).length := by omega
          have hax0 : axial ((segments (q :: b :: tail)).getD 0 ((0, 0), (0, 0))) = true :=
            segment_axial_of_pathCheck _ hp 0 h0lt
          have haxj : axial ((segments (q :: b :: tail)).getD j ((0, 0), (0, 0))) = true :=
            segment_axial_of_pathCheck _ hp j hj
          have hs0 : (segments (q :: b :: tail)).getD 0 ((0, 0), (0, 0)) = (q, b) := rfl
          have hqs0 : onSegment q (q, b) = true := by
            simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq]
            omega
          have hqneb : q ≠ b := by
            intro heq
            subst heq
            rw [hs0] at hax0
            simp [axial] at hax0
          by_contra hon
          have hqsj : onSegment q ((segments (q :: b :: tail)).getD j ((0, 0), (0, 0))) = true := by
            cases hval : onSegment q ((segments (q :: b :: tail)).getD j ((0, 0), (0, 0)))
            · exact False.elim (hon hval)
            · rfl
          have hpair :
              (if j == 0 + 1 then
                intersection ((segments (q :: b :: tail)).getD 0 ((0, 0), (0, 0)))
                  ((segments (q :: b :: tail)).getD j ((0, 0), (0, 0))) ==
                  .point ((q :: b :: tail).getD j (0, 0))
               else
                intersection ((segments (q :: b :: tail)).getD 0 ((0, 0), (0, 0)))
                  ((segments (q :: b :: tail)).getD j ((0, 0), (0, 0))) == .none) = true := by
            simp only [pathCheck, Bool.and_eq_true, List.all_eq_true] at hp
            have h := hp.2 0 (List.mem_range.mpr h0lt) j (List.mem_range.mpr hj)
            simpa [hj0] using h
          by_cases hj1 : j = 1
          · subst hj1
            simp only [show (1 == 0 + 1) = true by decide, ↓reduceIte, beq_iff_eq] at hpair
            have hgb : (q :: b :: tail).getD 1 (0, 0) = b := rfl
            rw [hs0, hgb] at hpair
            rw [hs0] at hax0
            exact hqneb (intersection_point_eq_of_onSegment (q, b) _ q b hax0 haxj hqs0 hqsj hpair)
          · have hneq : (j == 0 + 1) = false := by
              rw [beq_eq_false_iff_ne]; omega
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpair
            rw [hs0] at hpair hax0
            exact intersection_ne_none_of_onSegment (q, b) _ q hax0 haxj hqs0 hqsj hpair

/-- Lemma 5a, part 2 (non-vacuous): for a checked path `p` (`pathCheck p = true`),
every segment of `p` other than the initial segment (`j > 0`) stays at Chebyshev
distance at least `M` from the scaled head endpoint. This rules out a short
terminal segment whose path folds back toward the endpoint. -/
theorem other_segments_separated {M : Int} (hM : 1 ≤ M) (p : Path)
    (hp : pathCheck p = true) (j : Nat) (hj0 : 0 < j) (hj : j < (segments p).length)
    (x : Point) (hx : onSegment x (scaleSeg M ((segments p).getD j ((0, 0), (0, 0)))) = true) :
    M ≤ linf (scalePoint M (p.headD (0, 0))) x := by
  exact scaled_separation hM (p.headD (0, 0)) _
    (segment_axial_of_pathCheck p hp j hj)
    (head_not_on_other_segment p hp j hj0 hj) x hx

/-- Lemma 5a, part 3: if vertex `v` has a free first endpoint (`freeFirst ps v = true`),
then every lattice point on any segment of any other checked path `w ≠ v` stays at
Chebyshev distance at least `M` from `v`'s scaled free endpoint. -/
theorem other_path_separated {M : Int} (hM : 1 ≤ M) (ps : List Path)
    (v w : Nat) (hw : w < ps.length) (hne : w ≠ v)
    (hfree : freeFirst ps v = true)
    (hcheckw : pathCheck (ps.getD w []) = true)
    (s : Segment) (hs : s ∈ segments (ps.getD w []))
    (x : Point) (hx : onSegment x (scaleSeg M s) = true) :
    M ≤ linf (scalePoint M ((ps.getD v []).headD (0, 0))) x := by
  have hax : axial s = true := by
    simp only [pathCheck, Bool.and_eq_true, List.all_eq_true] at hcheckw
    exact hcheckw.1.2 s hs
  have hoff : onSegment ((ps.getD v []).headD (0, 0)) s = false := by
    simp only [freeFirst, List.all_eq_true] at hfree
    have h := hfree w (List.mem_range.mpr hw)
    have hneq : (w == v) = false := by rw [beq_eq_false_iff_ne]; exact hne
    simp only [hneq, Bool.false_or, Bool.not_eq_true'] at h
    cases hval : onSegment ((ps.getD v []).headD (0, 0)) s
    · rfl
    · have hany : (segments (ps.getD w [])).any (onSegment ((ps.getD v []).headD (0, 0))) = true :=
        List.any_eq_true.mpr ⟨s, hs, hval⟩
      rw [hany] at h
      cases h
  exact scaled_separation hM _ s hax hoff x hx

/-- Lemma 5a, part 4: distinct free endpoints are separated by Chebyshev distance
at least `M` after scaling. -/
theorem distinct_free_endpoints_separated {M : Int} (hM : 1 ≤ M) (ps : List Path)
    (v w : Nat) (hw : w < ps.length) (hne : w ≠ v)
    (hfree : freeFirst ps v = true)
    (hcheckw : pathCheck (ps.getD w []) = true) :
    M ≤ linf (scalePoint M ((ps.getD v []).headD (0, 0)))
             (scalePoint M ((ps.getD w []).headD (0, 0))) := by
  cases hpw : ps.getD w [] with
  | nil =>
      rw [hpw] at hcheckw
      simp [pathCheck] at hcheckw
  | cons qw rest =>
      cases rest with
      | nil =>
          rw [hpw] at hcheckw
          simp [pathCheck] at hcheckw
      | cons bw tail =>
          have hmem : (qw, bw) ∈ segments (ps.getD w []) := by
            rw [hpw]; simp [segments]
          have hpos : 0 < M := by omega
          have hon : onSegment (scalePoint M qw) (scaleSeg M (qw, bw)) = true := by
            rw [onSegment_scale hpos]
            simp only [onSegment, between, Bool.and_eq_true, decide_eq_true_eq]
            omega
          exact other_path_separated hM ps v w hw hne hfree hcheckw (qw, bw) hmem _ hon

/-! ### The window constants for F52 -/

/-- Chebyshev radius of the packaged gadget about the exposed point `(106, 0)`. -/
def rho : Int := 634

/-- Scaling factor. Two conditions are needed: `rho < M` keeps other core paths
(and non-initial segments of `P_t`) out of a single window, and `2 * rho < M`
keeps the windows of distinct attachment sites pairwise disjoint. -/
def scaleFactor : Int := 2 * rho + 1

theorem scaleFactor_val : scaleFactor = 1269 := by decide

theorem rho_bounds : rho < scaleFactor ∧ 2 * rho < scaleFactor := by decide

/-- The gadget certificate lies within Chebyshev distance `rho = 634` of the
exposed point `(106, 0)`. Checking segment endpoints suffices because Chebyshev
distance along an axial segment attains its maximum at an endpoint. -/
theorem gadget_radius :
    (gadgetPaths.all fun p => (segments p).all fun s =>
      decide (linf (106, 0) s.1 ≤ rho) && decide (linf (106, 0) s.2 ≤ rho)) = true := by
  decide

/-- The upward open ray at `(106, 0)` misses the entire gadget. -/
theorem gadget_ray_free : exposedPoint gadgetPaths 0 (106, 0) = true := by decide

#print axioms axial_scale
#print axioms intersection_scale
#print axioms contact_scale
#print axioms pairSafe_scale
#print axioms pathCheck_scale
#print axioms drawingCheck_scale
#print axioms freeFirst_scale
#print axioms scaled_separation
#print axioms head_not_on_other_segment
#print axioms other_segments_separated
#print axioms other_path_separated
#print axioms distinct_free_endpoints_separated
#print axioms scaleFactor_val
#print axioms rho_bounds
#print axioms gadget_radius
#print axioms gadget_ray_free

end CPGScaledWindowGeneral
