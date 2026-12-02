import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.B

namespace TuriMath.MinkowskiHlawka

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem covol_eq {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin n) ℤ L) :
    ZLattice.covolume L = |(Matrix.of fun i j => (b j : E n) i).det| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simp [OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped]
  rw [h1, mul_one, Module.Basis.det_apply]
  congr 2


theorem mem_S {n : ℕ} (L : Submodule ℤ (E n)) (r : ℝ) :
    r ∈ {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} ↔
      ∀ v ∈ L, v ≠ 0 → 2 * r ≤ ‖v‖ := by
  constructor
  · intro h v hv hv0
    by_contra hlt
    push Not at hlt
    have := h 0 L.zero_mem v hv (Ne.symm hv0)
    have h1 : (1/2 : ℝ) • v ∈ Metric.ball (0 : E n) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul]; simp; linarith
    have h2 : (1/2 : ℝ) • v ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (1/2 : ℝ) • v - v = (-(1/2 : ℝ)) • v := by module
      rw [this, norm_smul]; simp; linarith
    exact Set.disjoint_left.mp this h1 h2
  · intro h x hx y hy hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have := h (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy)
    linarith

theorem rad_spec {n : ℕ} (L : Submodule ℤ (E n)) (v0 : E n) (hv0 : v0 ∈ L) (hne : v0 ≠ 0) :
    (∀ r ∈ {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)},
        r ≤ A.packingRadius L) ∧
    A.packingRadius L ∈ {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} := by
  have hbdd : BddAbove {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} :=
    ⟨‖v0‖ / 2, fun r hr => by have := (mem_S L r).mp hr v0 hv0 hne; linarith⟩
  refine ⟨fun r hr => le_csSup hbdd hr, ?_⟩
  rw [mem_S]
  intro v hv hv0'
  have hne' : Set.Nonempty {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} :=
    ⟨0, (mem_S L 0).mpr fun v _ _ => by simp⟩
  have : A.packingRadius L ≤ ‖v‖ / 2 :=
    csSup_le hne' fun r hr => by have := (mem_S L r).mp hr v hv hv0'; linarith
  linarith

theorem zeta_eq (n : ℕ) (hn : 2 ≤ n) : (riemannZeta (n : ℂ)).re = B.zetaR n := by
  have h1 : (1 : ℝ) < ((n : ℂ)).re := by simp; exact_mod_cast hn
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  have : (∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ (n : ℂ)) = ((B.zetaR n : ℝ) : ℂ) := by
    rw [B.zetaR, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.cpow_natCast]; push_cast; rfl
  rw [this, Complex.ofReal_re]

theorem ballVol_eq (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    B.ballVolume n r = (volume (Metric.ball (0 : E n) r)).toReal := by
  have hset : {x : Fin n → ℝ | ∑ i, x i ^ 2 < r ^ 2} =
      WithLp.toLp 2 ⁻¹' Metric.ball (0 : E n) r := by
    rw [EuclideanSpace.ball_zero_eq r hr]
    rfl
  unfold B.ballVolume
  rw [hset, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_ball.nullMeasurableSet]

theorem ballVol_mono (n : ℕ) {r s : ℝ} (h : r ≤ s) :
    (volume (Metric.ball (0 : E n) r)).toReal ≤ (volume (Metric.ball (0 : E n) s)).toReal :=
  ENNReal.toReal_mono (measure_ball_lt_top).ne (measure_mono (Metric.ball_subset_ball h))

theorem A_imp_B : A.Statement → B.Statement := by
  intro h n hn
  obtain ⟨L, hd, hz, hineq⟩ := h n hn
  have := hd
  have := hz
  let b : Module.Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex
      (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin]
        have := ZLattice.rank ℝ L
        rw [Module.finrank_eq_card_chooseBasisIndex] at this
        simp [this]))
  have hn0 : 0 < n := by omega
  have hb0 : (b ⟨0, hn0⟩ : E n) ≠ 0 := by
    have := b.ne_zero ⟨0, hn0⟩
    simpa using this
  have hmem : (b ⟨0, hn0⟩ : E n) ∈ L := (b ⟨0, hn0⟩).2
  obtain ⟨hle, hin⟩ := rad_spec L _ hmem hb0
  -- positivity of the radius
  have hpos : 0 < A.packingRadius L := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 rfl
    have : ε / 2 ∈ {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} := by
      rw [mem_S]
      intro v hv hv0
      by_contra hlt
      push Not at hlt
      have : (⟨v, hv⟩ : L) ∈ Metric.ball (0 : L) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        show ‖v‖ < ε
        linarith
      have := hball this
      exact hv0 (by simpa using congrArg Subtype.val this)
    have := hle _ this
    linarith
  refine ⟨Matrix.of fun i j => (b j : E n) i, A.packingRadius L, ?_, hpos, ?_, ?_⟩
  · have := ZLattice.covolume_pos L
    rw [covol_eq L b] at this
    exact abs_pos.mp this
  · intro z hz0
    have hv : (∑ j, z j • (b j : E n)) ∈ L := sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (b j).2
    have hv0 : (∑ j, z j • (b j : E n)) ≠ 0 := by
      intro h0
      have : (∑ j, z j • b j : L) = 0 := Subtype.ext (by simpa using h0)
      exact hz0 (funext fun i => Fintype.linearIndependent_iff.mp b.linearIndependent z this i)
    have := (mem_S L _).mp hin _ hv hv0
    have hsq := EuclideanSpace.real_norm_sq_eq (∑ j, z j • (b j : E n))
    have h2 : (2 * A.packingRadius L) ^ 2 ≤ ‖∑ j, z j • (b j : E n)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) this 2
    rw [hsq] at h2
    convert h2 using 2
    congr 1
    simp [B.latticePoint, Finset.sum_apply, mul_comm]
  · rw [zeta_eq n hn] at hineq
    rw [ballVol_eq n _ hpos.le]
    unfold A.packingDensity at hineq
    rw [covol_eq L b] at hineq
    exact hineq


theorem B_imp_A : B.Statement → A.Statement := by
  intro h n hn
  obtain ⟨M, r, hdet, hr, hpack, hineq⟩ := h n hn
  have hli : LinearIndependent ℝ (fun j : Fin n => (WithLp.toLp 2 (fun i => M i j) : E n)) := by
    have h1 : LinearIndependent ℝ M.col :=
      Matrix.linearIndependent_cols_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let b0 : Module.Basis (Fin n) ℝ (E n) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hb0 : ∀ j i, b0 j i = M i j := by
    intro j i
    simp [b0]
  have hli' : LinearIndependent ℤ b0 := b0.linearIndependent.restrict_scalars' ℤ
  let bz : Module.Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b0)) := Module.Basis.span hli'
  refine ⟨Submodule.span ℤ (Set.range b0), inferInstance, inferInstance, ?_⟩
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range b0)) = |M.det| := by
    rw [covol_eq _ bz]
    congr 2
    ext i j
    simp [bz, Module.Basis.span_apply, hb0]
  -- r is admissible
  have hn0 : 0 < n := by omega
  have hmem : b0 ⟨0, hn0⟩ ∈ Submodule.span ℤ (Set.range b0) := Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨hle, -⟩ := rad_spec _ _ hmem (b0.ne_zero ⟨0, hn0⟩)
  have hrS : r ∈ {r : ℝ | ∀ x ∈ Submodule.span ℤ (Set.range b0), ∀ y ∈ Submodule.span ℤ (Set.range b0),
      x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)} := by
    rw [mem_S]
    intro v hv hv0
    have hrepr := (Module.Basis.mem_span_iff_repr_mem ℤ b0 v).mp hv
    choose z hz using hrepr
    have hvz : v = ∑ j, z j • b0 j := by
      conv_lhs => rw [← b0.sum_repr v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hz j]; simp [Int.cast_smul_eq_zsmul]
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hv0 (by simp [hvz])
    have h1 := hpack z hz0
    have h2 : ‖v‖ ^ 2 = ∑ i, B.latticePoint M z i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [hvz]
      simp [B.latticePoint, Finset.sum_apply, mul_comm, hb0]
    exact (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).mp (h2 ▸ h1)
  have hrle := hle r hrS
  rw [zeta_eq n hn]
  unfold A.packingDensity
  rw [hcov]
  calc B.zetaR n / 2 ^ (n - 1) ≤ B.ballVolume n r / |M.det| := hineq
    _ = (volume (Metric.ball (0 : E n) r)).toReal / |M.det| := by rw [ballVol_eq n r hr.le]
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (ballVol_mono n hrle) (abs_nonneg _)

theorem equiv : A.Statement ↔ B.Statement := ⟨A_imp_B, B_imp_A⟩

end TuriMath.MinkowskiHlawka
