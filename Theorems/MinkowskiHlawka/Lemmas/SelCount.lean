import Mathlib
import Theorems.MinkowskiHlawka.Equiv
import Theorems.MinkowskiHlawka.Lemmas.Reduction

/-!
# Mahler selection (issue #12), part 1: counting lattice points

* `exists_encard_gt`: multi-point Blichfeldt. If `vol S > m * covol L` then some translate
  `S - x` contains more than `m` points of `L`.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory ENNReal

variable {n : ℕ}

theorem exists_encard_gt {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]
    {S : Set (E n)} (hS : MeasurableSet S) {m : ℕ}
    (h : (m : ℝ≥0∞) * ENNReal.ofReal (ZLattice.covolume L) < volume S) :
    ∃ x : E n, (m : ℕ∞) < {g : L | (g : E n) + x ∈ S}.encard := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  have hfd := ZLattice.isAddFundamentalDomain b (volume : Measure (E n))
  set F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) with hF
  have hvolF : volume F = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd, measureReal_def,
      ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : VAddInvariantMeasure L (E n) (volume : Measure (E n)) :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (E n) volume)
  by_contra hcon
  push Not at hcon
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
  have key : volume S = ∑' g : L, ∫⁻ x in F, S.indicator 1 ((g : E n) + x) := by
    have := hfd.lintegral_eq_tsum'' (S.indicator (1 : E n → ℝ≥0∞))
    rw [lintegral_indicator_one hS] at this
    rw [this]
    rfl
  rw [key] at h
  have step : ∑' g : L, ∫⁻ x in F, S.indicator 1 ((g : E n) + x)
      = ∫⁻ x in F, ∑' g : L, S.indicator 1 ((g : E n) + x) := by
    rw [lintegral_tsum]
    intro g
    exact ((measurable_one.indicator hS).comp (measurable_const_add _)).aemeasurable
  rw [step] at h
  have hle : ∫⁻ x in F, ∑' g : L, S.indicator 1 ((g : E n) + x) ≤ ∫⁻ x in F, (m : ℝ≥0∞) := by
    apply lintegral_mono
    intro x
    have e : ∑' g : L, S.indicator (1 : E n → ℝ≥0∞) ((g : E n) + x)
        = ({g : L | (g : E n) + x ∈ S}.encard : ℝ≥0∞) := by
      have := tsum_set_const (s := {g : L | (g : E n) + x ∈ S}) (1 : ℝ≥0∞)
      rw [mul_one] at this
      rw [← this, tsum_subtype ({g : L | (g : E n) + x ∈ S}) (fun _ => (1 : ℝ≥0∞))]
      refine tsum_congr fun g => ?_
      by_cases hg : (g : E n) + x ∈ S <;> simp [Set.indicator, hg]
    show _ ≤ _
    simp only []
    rw [e]
    exact_mod_cast hcon x
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvolF] at hle
  exact absurd (h.trans_le hle) (lt_irrefl _)


/-- Packing in a thin neighbourhood of a hyperplane: if `T` is a `r`-separated finite subset of
the hyperplane `u^⊥` inside the ball of radius `R`, then stacking `J` copies of `T` along `u`
gives disjoint balls of radius `r/2`, which gives `|T| * J * (r/2)^n ≤ (R + J r + r/2)^n`. -/
theorem card_mul_le_of_hyperplane (hn : 1 ≤ n) {u : E n} (hu : ‖u‖ = 1) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (T : Finset (E n)) (hT : ∀ g ∈ T, inner ℝ u g = 0 ∧ ‖g‖ < R)
    (hsep : ∀ g ∈ T, ∀ g' ∈ T, g ≠ g' → r ≤ ‖g - g'‖) (J : ℕ) :
    (T.card : ℝ) * J * (r / 2) ^ n ≤ (R + J * r + r / 2) ^ n := by
  classical
  have : Nontrivial (E n) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  let p : E n × ℕ → E n := fun q => q.1 + ((q.2 : ℝ) * r) • u
  let I : Finset (E n × ℕ) := T ×ˢ Finset.range J
  have hnorm : ∀ (a : E n) (c : ℝ), inner ℝ u a = 0 → ‖a + c • u‖ ^ 2 = ‖a‖ ^ 2 + c ^ 2 := by
    intro a c ha
    rw [norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, ha, hu]
    simp
  have hdisj : (I : Set (E n × ℕ)).PairwiseDisjoint (fun q => Metric.ball (p q) (r / 2)) := by
    intro q hq q' hq' hne
    simp only [I, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hd : p q - p q' = (q.1 - q'.1) + (((q.2 : ℝ) - q'.2) * r) • u := by
      have e : ((q.2 : ℝ) - q'.2) * r = q.2 * r - q'.2 * r := by ring
      simp only [p]; rw [e, sub_smul]; abel
    rw [hd]
    have h0 : inner ℝ u (q.1 - q'.1) = 0 := by
      rw [inner_sub_right, (hT _ hq.1).1, (hT _ hq'.1).1, sub_zero]
    have h2 := hnorm _ (((q.2 : ℝ) - q'.2) * r) h0
    have key : r ^ 2 ≤ ‖(q.1 - q'.1) + (((q.2 : ℝ) - q'.2) * r) • u‖ ^ 2 := by
      rw [h2]
      by_cases h1 : q.1 = q'.1
      · have hj : q.2 ≠ q'.2 := fun h => hne (Prod.ext h1 h)
        have : (1 : ℝ) ≤ |(q.2 : ℝ) - q'.2| := by
          rcases lt_or_gt_of_ne hj with h | h
          · have : (q.2 : ℤ) + 1 ≤ q'.2 := by exact_mod_cast h
            have : (q.2 : ℝ) + 1 ≤ q'.2 := by exact_mod_cast this
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have : (q'.2 : ℤ) + 1 ≤ q.2 := by exact_mod_cast h
            have : (q'.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast this
            rw [abs_of_nonneg (by linarith)]; linarith
        have h3 : r ≤ |((q.2 : ℝ) - q'.2) * r| := by
          rw [abs_mul, abs_of_pos hr]; nlinarith
        have h4 : r ^ 2 ≤ (((q.2 : ℝ) - q'.2) * r) ^ 2 := by
          calc r ^ 2 ≤ |((q.2 : ℝ) - q'.2) * r| ^ 2 := pow_le_pow_left₀ hr.le h3 2
            _ = _ := sq_abs _
        nlinarith [sq_nonneg ‖q.1 - q'.1‖]
      · have := hsep _ hq.1 _ hq'.1 h1
        nlinarith [sq_nonneg ((((q.2 : ℝ) - q'.2) * r))]
    have : r ≤ ‖(q.1 - q'.1) + (((q.2 : ℝ) - q'.2) * r) • u‖ := by
      by_contra hlt
      push Not at hlt
      nlinarith [norm_nonneg ((q.1 - q'.1) + (((q.2 : ℝ) - q'.2) * r) • u)]
    linarith
  have hsub : ∀ q ∈ I, Metric.ball (p q) (r / 2) ⊆ Metric.ball (0 : E n) (R + J * r + r / 2) := by
    intro q hq
    simp only [I, Finset.mem_product, Finset.mem_range] at hq
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖p q‖ ≤ ‖q.1‖ + (q.2 : ℝ) * r := by
      calc ‖p q‖ ≤ ‖q.1‖ + ‖((q.2 : ℝ) * r) • u‖ := norm_add_le _ _
        _ = ‖q.1‖ + (q.2 : ℝ) * r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have h2 : (q.2 : ℝ) ≤ J := by exact_mod_cast hq.2.le
    have h3 := (hT _ hq.1).2
    have h4 : ‖y‖ ≤ ‖y - p q‖ + ‖p q‖ := by
      calc ‖y‖ = ‖(y - p q) + p q‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have hmeas : ∀ q ∈ I, MeasurableSet (Metric.ball (p q) (r / 2)) := fun q _ => measurableSet_ball
  have hV0 : volume (Metric.ball (0 : E n) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (Metric.ball (0 : E n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hbig : ∀ (x : E n) (t : ℝ), 0 ≤ t →
      volume (Metric.ball x t) = ENNReal.ofReal (t ^ n) * volume (Metric.ball (0 : E n) 1) := by
    intro x t ht
    rw [Measure.addHaar_ball volume x ht, finrank_euclideanSpace_fin]
  have h1 : volume (⋃ q ∈ I, Metric.ball (p q) (r / 2)) = ∑ q ∈ I, volume (Metric.ball (p q) (r / 2)) :=
    measure_biUnion_finset hdisj hmeas
  have h2 : volume (⋃ q ∈ I, Metric.ball (p q) (r / 2)) ≤ volume (Metric.ball (0 : E n) (R + J * r + r / 2)) :=
    measure_mono (Set.iUnion₂_subset hsub)
  rw [h1, hbig 0 _ (by positivity)] at h2
  simp_rw [hbig _ (r / 2) (by positivity)] at h2
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ((I.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ n)) ≤ ENNReal.ofReal ((R + J * r + r / 2) ^ n) := by
    rw [← mul_assoc] at h2
    exact (ENNReal.mul_le_mul_iff_left hV0 hVt).mp h2
  have h4 : ENNReal.ofReal ((I.card : ℝ) * (r / 2) ^ n) ≤ ENNReal.ofReal ((R + J * r + r / 2) ^ n) := by
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
  have hc : (I.card : ℝ) = T.card * J := by
    simp [I, Finset.card_product]
  rwa [hc] at h5


/-- **Bounded escape from a hyperplane.** There is a radius `C(n, r)` such that every covolume-1
lattice with minimum `≥ r` has a point of norm `≤ C` off every hyperplane `u^⊥`. -/
theorem exists_not_perp (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.covolume L = 1 → (∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖) →
      ∀ u : E n, ‖u‖ = 1 → ∃ ℓ ∈ L, ‖ℓ‖ ≤ C ∧ inner ℝ u ℓ ≠ 0 := by
  classical
  set V := (volume (Metric.ball (0 : E n) 1)).toReal with hV
  have hVpos : 0 < V := unitBall_volume_pos n
  set a : ℝ := (r / 2) ^ n with ha
  have hapos : 0 < a := by positivity
  set ρ : ℝ := 2 * r + 2 * 4 ^ n * r / (V * a) with hρ
  have hρ2 : 2 * r ≤ ρ := by
    have : 0 ≤ 2 * 4 ^ n * r / (V * a) := by positivity
    linarith
  have hρpos : 0 < ρ := by linarith
  refine ⟨2 * ρ, fun L _ _ hcov hmin u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  -- many lattice points in a ball
  set m : ℕ := ⌈V * ρ ^ n⌉₊ - 1 with hm
  have hceil : 0 < ⌈V * ρ ^ n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hm1 : (m : ℝ) < V * ρ ^ n := by
    have : (m : ℝ) + 1 = ⌈V * ρ ^ n⌉₊ := by
      rw [hm]; have : 1 ≤ ⌈V * ρ ^ n⌉₊ := hceil; push_cast [Nat.cast_sub this]; ring
    have h2 := Nat.ceil_lt_add_one (a := V * ρ ^ n) (by positivity)
    linarith
  have hm2 : V * ρ ^ n ≤ (m : ℝ) + 1 := by
    have : (m : ℝ) + 1 = ⌈V * ρ ^ n⌉₊ := by
      rw [hm]; have : 1 ≤ ⌈V * ρ ^ n⌉₊ := hceil; push_cast [Nat.cast_sub this]; ring
    rw [this]; exact Nat.le_ceil _
  have hvolρ : volume (Metric.ball (0 : E n) ρ) = ENNReal.ofReal (V * ρ ^ n) := by
    have h := volume_ball_eq hn hρpos.le
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top.ne : volume (Metric.ball (0 : E n) ρ) ≠ ⊤),
      h, mul_comm]
  have hlt : (m : ℝ≥0∞) * ENNReal.ofReal (ZLattice.covolume L) < volume (Metric.ball (0 : E n) ρ) := by
    rw [hcov, ENNReal.ofReal_one, mul_one, hvolρ, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hm1
  obtain ⟨x, hx⟩ := exists_encard_gt (L := L) measurableSet_ball hlt
  have hx' : ((m + 1 : ℕ) : ℕ∞) ≤ {g : L | (g : E n) + x ∈ Metric.ball (0 : E n) ρ}.encard := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hx
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hx'
  have hne : t.Nonempty := by
    rw [← Set.encard_pos, htc]; simp
  obtain ⟨g0, hg0⟩ := hne
  set s' : Set (E n) := (fun g : L => (g : E n) - (g0 : E n)) '' t with hs'
  have hinj : Function.Injective (fun g : L => (g : E n) - (g0 : E n)) := by
    intro g g' h
    simpa using h
  have hs'enc : s'.encard = ((m + 1 : ℕ) : ℕ∞) := by
    rw [hs', hinj.encard_image, htc]
  have hfin : s'.Finite := Set.finite_of_encard_eq_coe hs'enc
  set T : Finset (E n) := hfin.toFinset with hT
  have hTcard : T.card = m + 1 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hs'enc] at this
    exact_mod_cast this.symm
  have hTmem : ∀ y ∈ T, y ∈ L ∧ ‖y‖ < 2 * ρ := by
    intro y hy
    rw [hT, Set.Finite.mem_toFinset, hs'] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    have h1 := hts hg
    have h2 := hts hg0
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at h1 h2
    refine ⟨L.sub_mem g.2 g0.2, ?_⟩
    calc ‖(g : E n) - g0‖ = ‖((g : E n) + x) - ((g0 : E n) + x)‖ := by congr 1; abel
      _ ≤ ‖(g : E n) + x‖ + ‖(g0 : E n) + x‖ := norm_sub_le _ _
      _ < 2 * ρ := by linarith
  have hpack := card_mul_le_of_hyperplane hn hu hr (R := 2 * ρ) (by positivity) T
    (fun y hy => ⟨hcon y (hTmem y hy).1 (hTmem y hy).2.le, (hTmem y hy).2⟩)
    (fun y hy y' hy' hne => by
      apply hmin _ (L.sub_mem (hTmem y hy).1 (hTmem y' hy').1) (sub_ne_zero.mpr hne))
    (⌈ρ / r⌉₊)
  have hJ1 : ρ / r ≤ ⌈ρ / r⌉₊ := Nat.le_ceil _
  have hJ2 : (⌈ρ / r⌉₊ : ℝ) < ρ / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbase : 2 * ρ + ⌈ρ / r⌉₊ * r + r / 2 ≤ 4 * ρ := by
    have : (⌈ρ / r⌉₊ : ℝ) * r ≤ ρ + r := by
      have := mul_le_mul_of_nonneg_right hJ2.le hr.le
      rw [add_mul, div_mul_cancel₀ _ hr.ne'] at this; linarith
    linarith
  have hpow : (2 * ρ + ⌈ρ / r⌉₊ * r + r / 2) ^ n ≤ (4 * ρ) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  rw [hTcard] at hpack
  push_cast at hpack
  have hmain : V * ρ ^ n * (ρ / r) * a ≤ 4 ^ n * ρ ^ n := by
    calc V * ρ ^ n * (ρ / r) * a ≤ ((m : ℝ) + 1) * ⌈ρ / r⌉₊ * a := by
          apply mul_le_mul_of_nonneg_right _ hapos.le
          exact mul_le_mul hm2 hJ1 (by positivity) (by positivity)
      _ ≤ (2 * ρ + ⌈ρ / r⌉₊ * r + r / 2) ^ n := hpack
      _ ≤ (4 * ρ) ^ n := hpow
      _ = 4 ^ n * ρ ^ n := by rw [mul_pow]
  have hρn : 0 < ρ ^ n := by positivity
  have h2 : V * ρ * a / r ≤ 4 ^ n := by
    have : V * ρ * a / r * ρ ^ n ≤ 4 ^ n * ρ ^ n := by
      calc V * ρ * a / r * ρ ^ n = V * ρ ^ n * (ρ / r) * a := by ring
        _ ≤ _ := hmain
    exact le_of_mul_le_mul_right this hρn
  have h3 : 2 * 4 ^ n ≤ V * ρ * a / r := by
    have : V * ρ * a / r ≥ V * (2 * 4 ^ n * r / (V * a)) * a / r := by
      rw [ge_iff_le, div_le_div_iff_of_pos_right hr]
      have : (2 * 4 ^ n * r / (V * a)) ≤ ρ := by linarith
      nlinarith [mul_pos hVpos hapos]
    have e : V * (2 * 4 ^ n * r / (V * a)) * a / r = 2 * 4 ^ n := by
      field_simp
    linarith
  have : (0 : ℝ) < 4 ^ n := by positivity
  linarith


/-- **Bounded independent vectors.** Every covolume-1 lattice with minimum `≥ r` has `n` linearly
independent vectors of norm `≤ C(n, r)`. -/
theorem exists_bounded_indep (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.covolume L = 1 → (∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖) →
      ∃ β : Fin n → E n, LinearIndependent ℝ β ∧ (∀ i, β i ∈ L) ∧ ∀ i, ‖β i‖ ≤ C := by
  classical
  obtain ⟨C, hC⟩ := exists_not_perp hn hr
  refine ⟨C, fun L _ _ hcov hmin => ?_⟩
  set s : Set (E n) := {ℓ | ℓ ∈ L ∧ ‖ℓ‖ ≤ C} with hs
  have htop : Submodule.span ℝ s = ⊤ := by
    by_contra hne
    have hbot : (Submodule.span ℝ s)ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    set u : E n := (‖w‖⁻¹) • w with hu
    have hunorm : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have huW : u ∈ (Submodule.span ℝ s)ᗮ := Submodule.smul_mem _ _ hw
    obtain ⟨ℓ, hℓL, hℓC, hℓ⟩ := hC L hcov hmin u hunorm
    exact hℓ (Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (show ℓ ∈ s from ⟨hℓL, hℓC⟩)) huW)
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℝ s
  have hbtop : Submodule.span ℝ b = ⊤ := by rw [hbspan, htop]
  let B : Module.Basis b ℝ (E n) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbtop])
  have : Finite b := Module.Finite.finite_basis B
  have : Fintype b := Fintype.ofFinite b
  let e : b ≃ Fin n := B.indexEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B' := B.reindex e
  refine ⟨B', B'.linearIndependent, fun i => ?_, fun i => ?_⟩
  · have : B' i = (e.symm i : E n) := by simp [B', B]
    rw [this]; exact (hbs (e.symm i).2).1
  · have : B' i = (e.symm i : E n) := by simp [B', B]
    rw [this]; exact (hbs (e.symm i).2).2

end TuriMath.MinkowskiHlawka.Lemmas
