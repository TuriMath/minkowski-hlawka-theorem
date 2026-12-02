import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv
import Theorems.MinkowskiHlawka.Lemmas.Reduction
import Theorems.MinkowskiHlawka.Lemmas.Averaging

/-!
# Minkowski–Hlawka, Lemma 4 (issue #6): the Euclidean ball as a subset of `Fin n → ℝ`

`ballS n lam = {y | ‖toLp y‖ < lam}` satisfies the hypotheses of `cnt_limit` (Lemma 2).
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory Pointwise

variable {n : ℕ}

/-- The open Euclidean ball of radius `lam`, as a subset of `Fin n → ℝ`. -/
def ballS (n : ℕ) (lam : ℝ) : Set (Fin n → ℝ) := {y | ‖WithLp.toLp 2 y‖ < lam}

theorem ballS_eq (lam : ℝ) : ballS n lam = WithLp.toLp 2 ⁻¹' Metric.ball (0 : E n) lam := by
  ext y; simp [ballS]

theorem ballS_abs_le {lam : ℝ} {y : Fin n → ℝ} (hy : y ∈ ballS n lam) (i : Fin n) : |y i| ≤ lam := by
  have := PiLp.norm_apply_le (WithLp.toLp 2 y) i
  have h2 : ‖(WithLp.toLp 2 y : E n) i‖ = |y i| := by simp
  exact (h2 ▸ this).trans (le_of_lt hy)

theorem ballS_bounded (lam : ℝ) : Bornology.IsBounded (ballS n lam) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨lam, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
  · intro i
    rw [Real.norm_eq_abs]; exact ballS_abs_le hy i
  · exact (norm_nonneg (WithLp.toLp 2 y)).trans (le_of_lt (show ‖WithLp.toLp 2 y‖ < lam from hy))

theorem ballS_measurable (lam : ℝ) : MeasurableSet (ballS n lam) := by
  rw [ballS_eq]
  exact measurableSet_ball.preimage (PiLp.continuous_toLp 2 _).measurable

theorem ballS_frontier (hn : 1 ≤ n) (lam : ℝ) (hlam : lam ≠ 0) :
    volume (frontier (ballS n lam)) = 0 := by
  have : Nontrivial (E n) := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; rw [finrank_euclideanSpace_fin]; omega
  rw [ballS_eq]
  refine measure_mono_null (Continuous.frontier_preimage_subset (PiLp.continuous_toLp 2 _) _) ?_
  rw [frontier_ball _ hlam]
  rw [(PiLp.volume_preserving_toLp (Fin n)).measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere _ _ _

theorem ballS_star (lam : ℝ) ⦃x y : ℝ⦄ (hx : 0 < x) (hxy : x ≤ y) :
    x • ballS n lam ⊆ y • ballS n lam := by
  rintro _ ⟨s, hs, rfl⟩
  have hy : 0 < y := hx.trans_le hxy
  refine ⟨(x / y) • s, ?_, ?_⟩
  · have : ‖WithLp.toLp 2 ((x / y) • s)‖ = x / y * ‖WithLp.toLp 2 s‖ := by
      rw [show WithLp.toLp 2 ((x / y) • s) = (x / y) • (WithLp.toLp 2 s : E n) from rfl, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    show ‖WithLp.toLp 2 ((x / y) • s)‖ < lam
    rw [this]
    have h1 : x / y ≤ 1 := (div_le_one hy).mpr hxy
    have h0 : 0 ≤ ‖WithLp.toLp 2 s‖ := norm_nonneg _
    have hs' : ‖WithLp.toLp 2 s‖ < lam := hs
    nlinarith [div_pos hx hy]
  · simp only [smul_smul]; rw [mul_div_cancel₀ _ hy.ne']

theorem ballS_volume {lam : ℝ} (hn : 1 ≤ n) (hlam : 0 ≤ lam) :
    volume.real (ballS n lam) = lam ^ n * (volume (Metric.ball (0 : E n) 1)).toReal := by
  rw [ballS_eq, measureReal_def,
    (PiLp.volume_preserving_toLp (Fin n)).measure_preimage measurableSet_ball.nullMeasurableSet]
  exact volume_ball_eq hn hlam

end TuriMath.MinkowskiHlawka.Lemmas
