import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv

/-!
# Minkowski–Hlawka, Lemma 3 (issue #5): primitive-vector average via Möbius inversion

Pure integer-point counting, independent of the lattice family of Lemma 2 (#4).
For `S ⊆ ℝⁿ` bounded, `cnt S t` is the number of nonzero `x ∈ ℤⁿ` with `x / t ∈ S`, and
`pcnt S t` the number of those with coordinate gcd `1` (primitive in `ℤⁿ`).

* `tsum_moebius_div_pow`: `∑ μ(k)/kⁿ = 1/ζ(n)` for `n ≥ 2` (from Mathlib's L-series identities).
* `pcnt_eq`: Möbius inversion, `pcnt S t = ∑_{d ≥ 1} μ(d) cnt S (t/d)` (exact, finite sum).
* `primitive_limit`: if `cnt S t / tⁿ → v` as `t → ∞` (the conclusion of Lemma 2: `v = vol S`),
  then `pcnt S t / tⁿ → v / ζ(n)` (`ζ(n)` as `(riemannZeta n).re`, as in statement A).
  Dominated convergence (Tannery) with the bound `cnt S t ≤ (5 R t)ⁿ`.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius LSeries.notation

theorem summable_moebius_div_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable fun k : ℕ => ((μ k : ℤ) : ℝ) / (k : ℝ) ^ n := by
  have h := (LSeriesSummable_moebius_iff (s := (n : ℂ))).mpr (by simpa using (by omega : 1 < n))
  have h2 : Summable fun k : ℕ => ‖LSeries.term (fun k => ((μ k : ℤ) : ℂ)) (n : ℂ) k‖ := h.norm
  refine Summable.of_norm ?_
  refine h2.congr fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [LSeries.term_of_ne_zero hk, norm_div]

theorem tsum_moebius_div_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, ((μ k : ℤ) : ℝ) / (k : ℝ) ^ n = 1 / (riemannZeta (n : ℂ)).re := by
  have hs : 1 < (n : ℂ).re := by simpa using (by omega : 1 < n)
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h
  have hm : L (fun k => ((μ k : ℤ) : ℂ)) (n : ℂ) = ((∑' k : ℕ, ((μ k : ℤ) : ℝ) / (k : ℝ) ^ n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
  rw [hm] at h
  set m : ℝ := ∑' k : ℕ, ((μ k : ℤ) : ℝ) / (k : ℝ) ^ n
  have hz : riemannZeta (n : ℂ) = ((m⁻¹ : ℝ) : ℂ) := by
    have hm0 : (m : ℂ) ≠ 0 := by intro h0; rw [h0] at h; simp at h
    rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_left h
  rw [hz, Complex.ofReal_re, one_div, inv_inv]


/-! ### Counting integer points -/

section Counting

variable {n : ℕ}

/-- The real vector underlying an integer vector. -/
def castVec (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- gcd of the coordinates. -/
def vgcd (x : Fin n → ℤ) : ℕ := Finset.univ.gcd fun i => (x i).natAbs

/-- Number of nonzero integer points `x` with `x / t ∈ S`. -/
noncomputable def cnt (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S}

/-- Number of primitive (coordinate gcd `1`) integer points `x` with `x / t ∈ S`. -/
noncomputable def pcnt (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | x ≠ 0 ∧ vgcd x = 1 ∧ t⁻¹ • castVec x ∈ S}

/-- Integer box `[-M, M]^n`. -/
def box (n : ℕ) (M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

theorem card_box (n M : ℕ) : (box n M).card = (2 * M + 1) ^ n := by
  simp [box, Fintype.card_piFinset]
  congr 1; omega

theorem mem_box_of {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ} (ht : 0 < t)
    {M : ℕ} (hM : R * t ≤ M) {x : Fin n → ℤ} (hx : t⁻¹ • castVec x ∈ S) : x ∈ box n M := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h := hS _ hx i
  simp only [castVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht] at h
  have h2 : |(x i : ℝ)| ≤ R * t := by
    rw [inv_mul_le_iff₀ ht] at h; linarith
  have h3 : |(x i : ℝ)| ≤ M := h2.trans hM
  rw [← Int.cast_abs] at h3
  have := abs_le.mp (by exact_mod_cast h3 : |x i| ≤ (M : ℤ))
  exact this

open Classical in
theorem ncard_eq_card_filter {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) {M : ℕ} (hM : R * t ≤ M) (P : (Fin n → ℤ) → Prop) :
    Set.ncard {x : Fin n → ℤ | P x ∧ t⁻¹ • castVec x ∈ S} =
      ((box n M).filter fun x => P x ∧ t⁻¹ • castVec x ∈ S).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨mem_box_of hS ht hM h2, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩



theorem abs_le_of_mem {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) {x : Fin n → ℤ} (hx : t⁻¹ • castVec x ∈ S) (i : Fin n) : |(x i : ℝ)| ≤ R * t := by
  have h := hS _ hx i
  simp only [castVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht] at h
  rw [inv_mul_le_iff₀ ht] at h; linarith

theorem cnt_eq_zero {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) (h : R * t < 1) : cnt S t = 0 := by
  unfold cnt
  have hE : {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx0 hx
    apply hx0
    funext i
    have h1 := abs_le_of_mem hS ht hx i
    have : |(x i : ℝ)| < 1 := lt_of_le_of_lt h1 h
    have : |x i| < 1 := by exact_mod_cast this
    simpa using Int.abs_lt_one_iff.mp this
  rw [hE, Set.ncard_empty]

open Classical in
theorem cnt_le {S : Set (Fin n → ℝ)} {R : ℝ} (hR : 0 ≤ R) (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) : (cnt S t : ℝ) ≤ (5 * R * t) ^ n := by
  by_cases h : R * t < 1
  · rw [cnt_eq_zero hS ht h]
    simp only [Nat.cast_zero]
    positivity
  · push Not at h
    have hM : R * t ≤ (⌈R * t⌉₊ : ℕ) := Nat.le_ceil _
    unfold cnt
    have := ncard_eq_card_filter hS ht hM (fun x => x ≠ 0)
    rw [this]
    have h1 : (((box n ⌈R * t⌉₊).filter fun x => x ≠ 0 ∧ t⁻¹ • castVec x ∈ S).card : ℝ) ≤ (2 * ⌈R*t⌉₊ + 1) ^ n := by
      have := Finset.card_filter_le (box n ⌈R * t⌉₊) (fun x => x ≠ 0 ∧ t⁻¹ • castVec x ∈ S)
      rw [card_box] at this
      exact_mod_cast this
    suffices hh : ((2 * (⌈R * t⌉₊ : ℝ) + 1)) ^ n ≤ (5 * R * t) ^ n by convert h1.trans hh
    have h2 : (⌈R * t⌉₊ : ℝ) < R * t + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (2 * (⌈R * t⌉₊ : ℝ) + 1) ≤ 5 * R * t := by linarith
    exact pow_le_pow_left₀ (by positivity) h3 n



theorem dvd_vgcd_iff (d : ℕ) (x : Fin n → ℤ) : d ∣ vgcd x ↔ ∀ i, (d : ℤ) ∣ x i := by
  unfold vgcd
  rw [Finset.dvd_gcd_iff]
  simp [Int.natCast_dvd]

theorem vgcd_pos {x : Fin n → ℤ} (hx : x ≠ 0) : 0 < vgcd x := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  apply hx
  unfold vgcd at h
  rw [Finset.gcd_eq_zero_iff] at h
  funext i
  simpa using h i (Finset.mem_univ i)

theorem vgcd_le {x : Fin n → ℤ} (hx : x ≠ 0) {M : ℕ} (hM : x ∈ box n M) : vgcd x ≤ M := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have h1 : vgcd x ∣ (x i).natAbs := by
    have := (dvd_vgcd_iff (vgcd x) x).mp dvd_rfl i
    rwa [Int.natCast_dvd] at this
  have h2 : vgcd x ≤ (x i).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) h1
  have h3 := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hM) i))
  omega

theorem sum_divisors_moebius_ite (g : ℕ) :
    ∑ d ∈ g.divisors, (μ d : ℤ) = if g = 1 then 1 else 0 := by
  have := DFunLike.congr_fun (moebius_mul_coe_zeta) g
  rw [coe_mul_zeta_apply] at this
  rw [this, ArithmeticFunction.one_apply]

open Classical in
theorem pcnt_eq {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) {M : ℕ} (hM : R * t ≤ M) :
    (pcnt S t : ℤ) = ∑ d ∈ Finset.Icc 1 M, μ d * (cnt S (t / d) : ℤ) := by
  set B := (box n M).filter fun x => x ≠ 0 ∧ t⁻¹ • castVec x ∈ S with hB
  have hp : pcnt S t = (B.filter fun x => vgcd x = 1).card := by
    unfold pcnt
    have hs : {x : Fin n → ℤ | x ≠ 0 ∧ vgcd x = 1 ∧ t⁻¹ • castVec x ∈ S} =
        {x | (x ≠ 0 ∧ vgcd x = 1) ∧ t⁻¹ • castVec x ∈ S} := by ext x; simp [and_assoc]
    rw [hs, ncard_eq_card_filter hS ht hM (fun x => x ≠ 0 ∧ vgcd x = 1)]
    congr 1
    ext x
    simp only [hB, Finset.mem_filter]
    tauto
  have hc : ∀ d ∈ Finset.Icc 1 M, (cnt S (t / d) : ℤ) =
      (B.filter fun x => d ∣ vgcd x).card := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdne : d ≠ 0 := by omega
    have e1 : (B.filter fun x => d ∣ vgcd x).card =
        Set.ncard {x : Fin n → ℤ | (x ≠ 0 ∧ d ∣ vgcd x) ∧ t⁻¹ • castVec x ∈ S} := by
      rw [ncard_eq_card_filter hS ht hM (fun x => x ≠ 0 ∧ d ∣ vgcd x)]
      congr 1
      ext x
      simp only [hB, Finset.mem_filter]
      tauto
    have e2 : {x : Fin n → ℤ | (x ≠ 0 ∧ d ∣ vgcd x) ∧ t⁻¹ • castVec x ∈ S} =
        (fun y : Fin n → ℤ => fun i => (d : ℤ) * y i) '' {y | y ≠ 0 ∧ (t / d)⁻¹ • castVec y ∈ S} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨hx0, hdx⟩, hxS⟩
        have hdv := (dvd_vgcd_iff d x).mp hdx
        choose y hy using hdv
        have hyx : (fun i => (d : ℤ) * y i) = x := funext fun i => (hy i).symm
        refine ⟨y, ⟨?_, ?_⟩, hyx⟩
        · rintro rfl; apply hx0; rw [← hyx]; funext i; simp
        · have : castVec x = (d : ℝ) • castVec y := by
            funext i; simp [castVec, ← hyx]
          rw [this, smul_smul] at hxS
          convert hxS using 2
          field_simp
      · rintro ⟨y, ⟨hy0, hyS⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h; apply hy0; funext i
          have := congrFun h i
          simpa [hdne] using this
        · rw [dvd_vgcd_iff]; intro i; exact dvd_mul_right _ _
        · have : castVec (fun i => (d : ℤ) * y i) = (d : ℝ) • castVec y := by
            funext i; simp [castVec]
          rw [this, smul_smul]
          convert hyS using 2
          field_simp
    have hinj : Function.Injective (fun y : Fin n → ℤ => fun i => (d : ℤ) * y i) := by
      intro a b h; funext i
      have := congrFun h i
      simpa [hdne] using this
    rw [e1, e2, Set.ncard_image_of_injective _ hinj]
    rfl
  have hsum : ∀ x ∈ B, (if vgcd x = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 M, if d ∣ vgcd x then (μ d : ℤ) else 0 := by
    intro x hx
    rw [hB, Finset.mem_filter] at hx
    have hg0 := vgcd_pos hx.2.1
    have hgM := vgcd_le hx.2.1 hx.1
    rw [← Finset.sum_filter, ← sum_divisors_moebius_ite _]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨h3, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h3 hg0, (Nat.le_of_dvd hg0 h3).trans hgM⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, hg0.ne'⟩
  rw [hp, Finset.card_filter]
  push_cast
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hc d hd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]



theorem pcnt_div_eq_tsum {S : Set (Fin n → ℝ)} {R : ℝ} (hR : 0 ≤ R) (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R)
    {t : ℝ} (ht : 0 < t) :
    (pcnt S t : ℝ) / t ^ n =
      ∑' d : ℕ, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ n * ((cnt S (t / d) : ℝ) / (t / d) ^ n) := by
  set M := ⌈R * t⌉₊ with hMdef
  have hM : R * t ≤ M := Nat.le_ceil _
  have h1 := pcnt_eq hS ht hM
  have h2 : (pcnt S t : ℝ) = ∑ d ∈ Finset.Icc 1 M, ((μ d : ℤ) : ℝ) * (cnt S (t / d) : ℝ) := by
    exact_mod_cast h1
  rw [tsum_eq_sum (s := Finset.Icc 1 M)]
  · rw [h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [div_pow]
    field_simp
  · intro d hd
    simp only [Finset.mem_Icc, not_and_or, not_le] at hd
    rcases hd with hd | hd
    · have : d = 0 := by omega
      subst this; simp
    · have hdpos : (0 : ℝ) < d := by
        have : (0:ℝ) ≤ M := Nat.cast_nonneg _
        have : (M : ℝ) < d := by exact_mod_cast hd
        linarith
      have : R * (t / d) < 1 := by
        have h3 : (M : ℝ) + 1 ≤ d := by exact_mod_cast hd
        have h4 : (M : ℝ) < R * t + 1 := Nat.ceil_lt_add_one (by positivity)
        rw [mul_div_assoc', div_lt_one hdpos]
        linarith
      rw [cnt_eq_zero hS (by positivity) this]
      simp

theorem primitive_limit {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n → ℝ)} (hSb : Bornology.IsBounded S)
    {v : ℝ} (h : Tendsto (fun t : ℝ => (cnt S t : ℝ) / t ^ n) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ => (pcnt S t : ℝ) / t ^ n) atTop (𝓝 (v / (riemannZeta (n : ℂ)).re)) := by
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).mp hSb
  set R := |R0| with hRdef
  have hR : 0 ≤ R := abs_nonneg _
  have hS : ∀ y ∈ S, ∀ i, |y i| ≤ R := by
    intro y hy i
    have := hR0 hy
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (((norm_le_pi_norm y i).trans this).trans (le_abs_self _) : ‖y i‖ ≤ R) |>.trans_eq' (Real.norm_eq_abs _).symm
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (t : ℝ) (d : ℕ) => ((μ d : ℤ) : ℝ) / (d : ℝ) ^ n * ((cnt S (t / d) : ℝ) / (t / d) ^ n))
    (g := fun d : ℕ => ((μ d : ℤ) : ℝ) / (d : ℝ) ^ n * v)
    (bound := fun d : ℕ => (5 * R) ^ n * (1 / (d : ℝ) ^ n))
    ?_ ?_ ?_
  · have e : ∑' d : ℕ, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ n * v = v / (riemannZeta (n : ℂ)).re := by
      rw [tsum_mul_right, tsum_moebius_div_pow hn]; ring
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (pcnt_div_eq_tsum hR hS ht).symm
  · have : Summable fun d : ℕ => 1 / (d : ℝ) ^ n := by
      simpa using Real.summable_one_div_nat_pow.mpr (by omega : 1 < n)
    exact this.mul_left _
  · intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · refine Tendsto.const_mul _ ?_
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
      exact h.comp (tendsto_id.atTop_div_const hdpos)
  · filter_upwards [eventually_gt_atTop 0] with t ht d
    rcases eq_or_ne d 0 with rfl | hd
    · have h0 : (0:ℝ) ^ n = 0 := zero_pow (by omega)
      simp [h0]
    · have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hb := cnt_le hR hS (div_pos ht hdpos)
      have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h5 : (cnt S (t / d) : ℝ) / (t / d) ^ n ≤ (5 * R) ^ n := by
        rw [div_le_iff₀ (by positivity)]
        calc (cnt S (t / d) : ℝ) ≤ (5 * R * (t / d)) ^ n := hb
          _ = (5 * R) ^ n * (t / d) ^ n := mul_pow _ _ _
      have h6 : 0 ≤ (cnt S (t / d) : ℝ) / (t / d) ^ n := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg h6, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ)^n)]
      calc |((μ d : ℤ) : ℝ)| / (d : ℝ) ^ n * ((cnt S (t / d) : ℝ) / (t / d) ^ n)
          ≤ 1 / (d : ℝ) ^ n * (5 * R) ^ n := by gcongr
        _ = (5 * R) ^ n * (1 / (d : ℝ) ^ n) := by ring

end Counting

end TuriMath.MinkowskiHlawka.Lemmas
