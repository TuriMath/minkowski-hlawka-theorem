import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv

/-!
# Minkowski–Hlawka, Lemma 1 (issue #3): reduction and unit-ball volume facts

* `volume_ball_eq`: scaling of Euclidean balls, `vol(B_r) = r^n vol(B_1)`.
* `unitBall_volume_pos`: `0 < vol(B_1)` (as a real number).
* `packingRadius_ge`: a lattice with no nonzero vector of norm `< λ` has packing radius `≥ λ/2`.
* `reduction`: for `n ≥ 2`, a lattice of covolume 1 with no nonzero vector of norm `< λ`
  where `2 c ≤ vol(B_1) λ^n` has packing density `≥ c / 2^(n-1)`.
* `reduction_zeta`: the same with `c = ζ(n)` as in statement A.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory

/-- Volume of a Euclidean ball scales as `r ^ n`. -/
theorem volume_ball_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E n) r)).toReal =
      r ^ n * (volume (Metric.ball (0 : E n) 1)).toReal := by
  have : Nontrivial (E n) := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; rw [finrank_euclideanSpace_fin]; omega
  rw [Measure.addHaar_ball volume (0 : E n) hr, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The unit ball has positive finite volume. -/
theorem unitBall_volume_pos (n : ℕ) : 0 < (volume (Metric.ball (0 : E n) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- Volume of balls is monotone in the radius (as a real number). -/
theorem volume_ball_mono (n : ℕ) {r s : ℝ} (h : r ≤ s) :
    (volume (Metric.ball (0 : E n) r)).toReal ≤ (volume (Metric.ball (0 : E n) s)).toReal :=
  ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball h))

/-- A full-rank lattice in dimension `n ≥ 1` has a nonzero point. -/
theorem exists_ne_zero_mem {n : ℕ} (hn : 1 ≤ n) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 := by
  by_contra h
  push Not at h
  have hL : L = ⊥ := by
    rw [eq_bot_iff]; intro v hv; exact h v hv
  have h1 : Submodule.span ℝ (L : Set (E n)) = ⊤ := IsZLattice.span_top (K := ℝ) (L := L)
  rw [hL] at h1
  have h2 : Module.finrank ℝ (E n) = 0 := by
    have : (Submodule.span ℝ ((⊥ : Submodule ℤ (E n)) : Set (E n))) = ⊥ := by
      simp
    rw [this] at h1
    have := finrank_top ℝ (E n)
    rw [← h1] at this
    simpa using this.symm
  rw [finrank_euclideanSpace_fin] at h2
  omega

/-- If `L` has no nonzero vector of norm `< lam`, its packing radius is at least `lam / 2`. -/
theorem packingRadius_ge {n : ℕ} (hn : 1 ≤ n) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    {lam : ℝ} (h : ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖) : lam / 2 ≤ A.packingRadius L := by
  obtain ⟨v0, hv0, hne⟩ := exists_ne_zero_mem hn L
  refine (rad_spec L v0 hv0 hne).1 _ ?_
  rw [mem_S]
  intro v hv hv0'
  have := h v hv hv0'
  linarith

/-- **Reduction.** For `n ≥ 2`, a lattice of covolume 1 with no nonzero vector of norm `< lam`
(`0 ≤ lam`) and `2 c ≤ vol(B_1) lam^n` has packing density `≥ c / 2^(n-1)`. -/
theorem reduction {n : ℕ} (hn : 2 ≤ n) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1) {lam c : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖)
    (hc : 2 * c ≤ (volume (Metric.ball (0 : E n) 1)).toReal * lam ^ n) :
    c / (2 : ℝ) ^ (n - 1) ≤ A.packingDensity L := by
  have h1 := packingRadius_ge (by omega) L h
  have h2 := volume_ball_mono n h1
  rw [volume_ball_eq (by omega) (by positivity)] at h2
  unfold A.packingDensity
  rw [hcov, div_one]
  refine le_trans ?_ h2
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hv := (unitBall_volume_pos n).le
  have : (lam / 2) ^ n * (volume (Metric.ball (0 : E n) 1)).toReal
      = (volume (Metric.ball (0 : E n) 1)).toReal * lam ^ n / (2 * 2 ^ (n - 1)) := by
    rw [div_pow, hpow]; ring
  rw [this, div_le_div_iff₀ hp (by positivity)]
  nlinarith

/-- The reduction in the exact form used by statement A: `c = ζ(n)`. -/
theorem reduction_zeta {n : ℕ} (hn : 2 ≤ n) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖)
    (hc : 2 * (riemannZeta (n : ℂ)).re ≤ (volume (Metric.ball (0 : E n) 1)).toReal * lam ^ n) :
    (riemannZeta (n : ℂ)).re / (2 : ℝ) ^ (n - 1) ≤ A.packingDensity L :=
  reduction hn L hcov hlam h hc

end TuriMath.MinkowskiHlawka.Lemmas
