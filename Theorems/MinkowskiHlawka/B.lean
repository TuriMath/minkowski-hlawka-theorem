import Mathlib

/-!
# Minkowski–Hlawka theorem — statement B (Gauss, blind)

Source (Wikipedia, "Minkowski–Hlawka theorem"):
> there is a lattice in Euclidean space of dimension n, such that the corresponding best packing of
> hyperspheres with centres at the lattice points has density Δ satisfying Δ ≥ ζ(n) / 2^(n-1).

Phrasing chosen here: everything in coordinates.
-/

namespace TuriMath.MinkowskiHlawka.B

open MeasureTheory

/-- The lattice point `M z = ∑ⱼ zⱼ • (column j of M)` for an integer vector `z`. -/
def latticePoint {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i => ∑ j, M i j * (z j : ℝ)

/-- Open balls of radius `r` centred at the lattice points are pairwise disjoint: two distinct
lattice points are at Euclidean distance at least `2r`, i.e. every nonzero lattice vector has
squared length at least `(2r)²`. -/
def Packs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∀ z : Fin n → ℤ, z ≠ 0 → (2 * r) ^ 2 ≤ ∑ i, latticePoint M z i ^ 2

/-- Volume of the open Euclidean ball `{x : ∑ xᵢ² < r²}` of radius `r` in `ℝⁿ` (Lebesgue measure). -/
noncomputable def ballVolume (n : ℕ) (r : ℝ) : ℝ :=
  (volume {x : Fin n → ℝ | ∑ i, x i ^ 2 < r ^ 2}).toReal

/-- `ζ(n) = ∑_{k ≥ 1} 1 / kⁿ`, written as a real series. -/
noncomputable def zetaR (n : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n

/-- **Minkowski–Hlawka.** Source → Lean, one line each:
* "dimension n > 1"                         → `∀ n : ℕ, 2 ≤ n →`
* "there is a lattice in Euclidean space"   → `∃ M`, `M.det ≠ 0`: the lattice is `{M z : z ∈ ℤⁿ}`,
                                              the integer span of the n independent columns of `M`
* "packing of hyperspheres with centres at the lattice points" → `∃ r > 0, Packs M r`
                                              (open balls of radius `r` at lattice points pairwise disjoint)
* "density Δ"                               → `ballVolume n r / |M.det|`
                                              (one ball per fundamental cell, whose volume is `|det M|`)
* "Δ ≥ ζ(n) / 2^(n-1)"                      → `zetaR n / 2 ^ (n - 1) ≤ ballVolume n r / |M.det|`
* "the best packing has density ≥ …"        → existence of *some* admissible radius `r` with that
                                              density. Equivalent: the best radius is the largest
                                              admissible one (half the shortest nonzero vector), and
                                              density increases with `r`, so best ≥ any admissible
                                              one; conversely take `r` = the best radius.
-/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ),
      M.det ≠ 0 ∧ 0 < r ∧ Packs M r ∧
        zetaR n / 2 ^ (n - 1) ≤ ballVolume n r / |M.det|

/-! ## Sanity section

Concrete cases in dimension 2, where the bound reads `Δ ≥ ζ(2)/2 = π²/12 ≈ 0.822`.
* The square lattice `ℤ²` packs discs of radius `1/2`, density `π/4 ≈ 0.785`: below the bound, and
  no larger radius is admissible (the vector `(1,0)` has length 1). So the bound is not trivial.
* The hexagonal lattice (columns `(1,0)`, `(1/2, √3/2)`) packs discs of radius `1/2`,
  density `π/(2√3) ≈ 0.907 ≥ 0.822`, so `n = 2` of the statement holds with it.
-/

/-- `ζ(2) = π²/6` for our real series. -/
lemma zetaR_two : zetaR 2 = Real.pi ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).mpr (by simpa using hasSum_zeta_two)
  simpa [zetaR, one_div] using h.tsum_eq

/-- Area of the disc of radius `r ≥ 0` is `π r²`. -/
lemma ballVolume_two (r : ℝ) (hr : 0 ≤ r) : ballVolume 2 r = Real.pi * r ^ 2 := by
  have hset : {x : Fin 2 → ℝ | ∑ i, x i ^ 2 < r ^ 2} =
      WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [EuclideanSpace.ball_zero_eq r hr]
    rfl
  unfold ballVolume
  rw [hset, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- A nonzero integer vector in `ℤ²` has `z₀² + z₀z₁ + z₁² ≥ 1` (and `z₀² + z₁² ≥ 1`). -/
lemma int_vec_ne_zero (z : Fin 2 → ℤ) (hz : z ≠ 0) :
    1 ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 ∧ 1 ≤ z 0 ^ 2 + z 1 ^ 2 := by
  have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_ne_iff, not_ne_iff] at hc
    exact hz (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  rcases h with h | h
  · have : 1 ≤ z 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (z 0)]
    constructor <;> nlinarith [sq_nonneg (z 0 + 2 * z 1), sq_nonneg (z 1)]
  · have : 1 ≤ z 1 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (z 1)]
    constructor <;> nlinarith [sq_nonneg (2 * z 0 + z 1), sq_nonneg (z 0)]

/-- The hypotheses can hold together: `ℤ²` (identity matrix) with `r = 1/2` is a valid packing. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧ (0 : ℝ) < 1 / 2 ∧
    Packs (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) := by
  refine ⟨by simp, by norm_num, ?_⟩
  intro z hz
  simp only [latticePoint, Matrix.one_apply, Fin.sum_univ_two]
  simp
  exact_mod_cast (int_vec_ne_zero z hz).2

/-- For `ℤ²` no radius above `1/2` packs: the lattice vector `(1,0)` has length `1`. -/
example (r : ℝ) (h : Packs (1 : Matrix (Fin 2) (Fin 2) ℝ) r) : r ^ 2 ≤ 1 / 4 := by
  have := h ![1, 0] (by decide)
  simp [latticePoint, Matrix.one_apply, Fin.sum_univ_two] at this
  nlinarith [abs_nonneg r, sq_abs r]

/-- `ℤ²` at its best radius `1/2` has density `π/4`, which is *below* `ζ(2)/2 = π²/12`
(as `π > 3`): the bound does not hold for every lattice. -/
example : ballVolume 2 (1 / 2) / |(1 : Matrix (Fin 2) (Fin 2) ℝ).det| < zetaR 2 / 2 ^ (2 - 1) := by
  rw [ballVolume_two _ (by norm_num), zetaR_two]
  simp
  nlinarith [Real.pi_gt_three]

/-- The hexagonal lattice: columns `(1, 0)` and `(1/2, √3/2)`. -/
noncomputable def hex : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, Real.sqrt 3 / 2]

/-- Case `n = 2` of the statement holds, witnessed by the hexagonal lattice with `r = 1/2`. -/
example : ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ),
    M.det ≠ 0 ∧ 0 < r ∧ Packs M r ∧ zetaR 2 / 2 ^ (2 - 1) ≤ ballVolume 2 r / |M.det| := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hdet : hex.det = Real.sqrt 3 / 2 := by simp [hex, Matrix.det_fin_two]
  refine ⟨hex, 1 / 2, by rw [hdet]; positivity, by norm_num, ?_, ?_⟩
  · intro z hz
    have key := (int_vec_ne_zero z hz).1
    have key' : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 + z 0 * z 1 + z 1 ^ 2 := by exact_mod_cast key
    simp only [latticePoint, hex, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    simp
    nlinarith
  · rw [ballVolume_two _ (by norm_num), zetaR_two, hdet, abs_of_pos (by positivity)]
    -- π²/12 ≤ π/(2√3)  ⇔  π √3 ≤ 6; true as π < 3.15 and √3 < 1.75.
    have hpi := Real.pi_lt_d2
    have hs3 : Real.sqrt 3 < 1.75 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]

end TuriMath.MinkowskiHlawka.B
