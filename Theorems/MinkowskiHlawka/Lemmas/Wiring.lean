import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv
import Theorems.MinkowskiHlawka.Lemmas.Reduction
import Theorems.MinkowskiHlawka.Lemmas.Pairing
import Theorems.MinkowskiHlawka.Lemmas.Averaging
import Theorems.MinkowskiHlawka.Lemmas.Primitive
import Theorems.MinkowskiHlawka.Lemmas.Family
import Theorems.MinkowskiHlawka.Lemmas.Ball

/-!
# Minkowski–Hlawka, Lemma 4 (issue #6): pairing and the family lemma

* `pcntA_zero_or_two`: primitive points come in pairs `±x`, so `pcntA` is `0` or `≥ 2`.
* `no_short_of_pcntA_zero`: if `t⁻¹ Lam p a` has no primitive point in the ball, it has no nonzero
  point there (for `lam t < p`).
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory Averaging Family

variable {n : ℕ}

theorem pcntA_zero_or_two (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) {lam t : ℝ} (ht : 0 < t) :
    pcntA p a (ballS n lam) t = 0 ∨ 2 ≤ pcntA p a (ballS n lam) t := by
  by_cases h0 : pcntA p a (ballS n lam) t = 0
  · exact Or.inl h0
  right
  set Q := {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ ballS n lam}
    with hQ
  have hfin : Q.Finite := (finite_pts (ballS_bounded lam) ht).subset fun x hx => hx.2
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero h0
  have hxx : x ≠ -x := by
    intro e
    apply hx.1.1
    funext i
    have := congrFun e i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    omega
  have hneg : -x ∈ Q := by
    obtain ⟨⟨hx0, hg, hL⟩, hS⟩ := hx
    refine ⟨⟨neg_ne_zero.mpr hx0, ?_, ?_⟩, ?_⟩
    · simp only [Averaging.vgcd, Lemmas.vgcd] at hg ⊢
      simpa using hg
    · have : x ∈ LamAdd p a := (mem_LamAdd p).mpr hL
      exact (mem_LamAdd p).mp (neg_mem this)
    · have : t⁻¹ • castVec (-x) = -(t⁻¹ • castVec x) := by
        funext i; simp [castVec]
      show ‖WithLp.toLp 2 (t⁻¹ • castVec (-x))‖ < lam
      rw [this, show WithLp.toLp 2 (-(t⁻¹ • castVec x)) = -(WithLp.toLp 2 (t⁻¹ • castVec x) : E n)
        from rfl, norm_neg]
      exact hS
  have : ({x, -x} : Set (Fin n → ℤ)).ncard = 2 := Set.ncard_pair hxx
  rw [← this]
  exact Set.ncard_le_ncard (by
    intro y hy
    rcases hy with rfl | rfl
    · exact hx
    · exact hneg) hfin

theorem no_short_of_pcntA_zero (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hRt : lam * t < p)
    (hz : pcntA p a (ballS n lam) t = 0) :
    ∀ v ∈ Lat p a ht.ne', v ≠ 0 → lam ≤ ‖v‖ := by
  intro v hv hv0
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxL, rfl⟩ := (mem_Lat p ht.ne' v).mp hv
  have hmemS : ∀ y : Fin n → ℤ, t⁻¹ • castVec y ∈ ballS n lam ↔ ‖phi t y‖ < lam := by
    intro y; rw [phi_eq_toLp]; rfl
  have hx0 : x ≠ 0 := by rintro rfl; exact hv0 (map_zero _)
  have hxS : t⁻¹ • castVec x ∈ ballS n lam := (hmemS x).mpr hlt
  -- no point divisible by p
  have hDv : cntDv p (ballS n lam) t = 0 := cntDv_eq_zero p (fun y hy i => ballS_abs_le hy i) ht hRt
  have hfD : {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ ballS n lam}.Finite :=
    (finite_pts (ballS_bounded lam) ht).subset fun x hx => hx.2
  have hDv' : {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ ballS n lam} = ∅ :=
    (Set.ncard_eq_zero hfD).mp hDv
  have hfP : {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ ballS n lam}.Finite :=
    (finite_pts (ballS_bounded lam) ht).subset fun x hx => hx.2
  have hPz : {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ ballS n lam}
      = ∅ :=
    (Set.ncard_eq_zero hfP).mp hz
  set k := Lemmas.vgcd x with hk
  have hkpos : 0 < k := vgcd_pos hx0
  have hdvd : ∀ i, (k : ℤ) ∣ x i := (dvd_vgcd_iff k x).mp dvd_rfl
  set y : Fin n → ℤ := fun i => x i / k with hy
  have hxy : ∀ i, x i = k * y i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
  have hxk : x = k • y := by funext i; simp [hxy i]
  have hgy : Lemmas.vgcd y = 1 := by
    have h1 : ∀ i, (Lemmas.vgcd y : ℤ) ∣ y i := (dvd_vgcd_iff _ y).mp dvd_rfl
    have h2 : k * Lemmas.vgcd y ∣ k := by
      rw [hk]
      refine (dvd_vgcd_iff _ x).mpr fun i => ?_
      rw [hxy i]; push_cast
      exact mul_dvd_mul_left _ (h1 i)
    have h3 : Lemmas.vgcd y ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hkpos (by simpa using h2)
    exact Nat.dvd_one.mp h3
  have hy0 : y ≠ 0 := by
    rintro h; apply hx0; rw [hxk, h]; simp
  -- y is in the ball
  have hphi : phi t x = k • phi t y := by rw [hxk, map_nsmul]
  have hnorm : ‖phi t x‖ = k * ‖phi t y‖ := by
    rw [hphi, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hyS : t⁻¹ • castVec y ∈ ballS n lam := by
    rw [hmemS]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    nlinarith [norm_nonneg (phi t y)]
  -- k is invertible mod p
  have hkp : (k : ZMod p) ≠ 0 := by
    intro h0
    have : x ∈ {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ ballS n lam} := by
      refine ⟨⟨hx0, ?_⟩, hxS⟩
      funext i
      have : ((x i : ℤ) : ZMod p) = (k : ZMod p) * (y i : ZMod p) := by
        rw [hxy i]; push_cast; ring
      simp [red, this, h0]
    rw [hDv'] at this; exact this
  have hyL : y ∈ Lam p a := by
    obtain ⟨c, hc⟩ := hxL
    refine ⟨(k : ZMod p)⁻¹ * c, ?_⟩
    funext i
    have h1 : ((x i : ℤ) : ZMod p) = (k : ZMod p) * (y i : ZMod p) := by
      rw [hxy i]; push_cast; ring
    have h2 := congrFun hc i
    simp only [red, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1] at h2
    rw [mul_assoc, ← h2, ← mul_assoc, inv_mul_cancel₀ hkp, one_mul]
  have : y ∈ {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ ballS n lam} :=
    ⟨⟨hy0, hgy, hyL⟩, hyS⟩
  rw [hPz] at this; exact this

open Filter Topology in
/-- **Family lemma.** If `vol(B_1) lam^n < 2 ζ(n)`, some covolume-1 lattice has no nonzero vector of
norm `< lam`. -/
theorem family_exists (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (h : (volume (Metric.ball (0 : E n) 1)).toReal * lam ^ n < 2 * (riemannZeta (n : ℂ)).re) :
    ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖ := by
  classical
  set V := (volume (Metric.ball (0 : E n) 1)).toReal with hV
  set z := (riemannZeta (n : ℂ)).re with hz
  have hzpos : 0 < z := zeta_re_pos hn
  have hn1 : 1 ≤ n := by omega
  have hlim : Tendsto (fun t : ℝ => (Averaging.cnt (ballS n lam) t : ℝ) / t ^ n) atTop
      (𝓝 (lam ^ n * V)) := by
    have := Averaging.cnt_limit hn1 (ballS_bounded lam) (ballS_measurable lam)
      (ballS_frontier hn1 lam hlam.ne') (ballS_star lam)
    rwa [ballS_volume hn1 hlam.le] at this
  have hprim := primitive_limit hn (ballS_bounded lam) hlim
  have hv : lam ^ n * V / z < 2 := by
    rw [div_lt_iff₀ hzpos]; linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hprim.eventually (gt_mem_nhds hv))
  set N1 := max N0 1 with hN1
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈N1 ^ n⌉₊ + ⌈lam ^ n⌉₊ + 2)
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set t : ℝ := ((p : ℝ) ^ (n - 1)) ^ ((1 : ℝ) / n) with htdef
  have htpos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have htn : t ^ n = (p : ℝ) ^ (n - 1) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn0,
      Real.rpow_one]
  have hN1pos : 1 ≤ N1 := le_max_right _ _
  have hppow : (p : ℝ) ≤ (p : ℝ) ^ (n - 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpN : N1 ^ n ≤ (p : ℝ) := by
    have : (⌈N1 ^ n⌉₊ : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈N1 ^ n⌉₊ ≤ p)
    exact (Nat.le_ceil _).trans this
  have hplam : lam ^ n < p := by
    have : (⌈lam ^ n⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : ⌈lam ^ n⌉₊ + 1 ≤ p)
    linarith [Nat.le_ceil (lam ^ n)]
  have htN : N1 ≤ t := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt htpos.le (by omega : n ≠ 0)
    linarith
  have hlt : lam * t < p := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge n
    rw [mul_pow, htn] at this
    have h2 : (p : ℝ) ^ n = p * p ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  -- the average
  have hsum := sum_pcntA (n := n) p (S := ballS n lam) (ballS_bounded lam) htpos
  have hpc : (Lemmas.pcnt (ballS n lam) t : ℝ) < 2 * (p : ℝ) ^ (n - 1) := by
    have := hN0 t ((le_max_left _ _).trans htN)
    rw [div_lt_iff₀ (by positivity), htn] at this
    linarith
  have hpcN : Lemmas.pcnt (ballS n lam) t < 2 * p ^ (n - 1) := by exact_mod_cast hpc
  have hcard : (Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0)).card = p ^ n - 1 := by
    rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hone : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ hp.pos
  have hsumlt : ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0),
      pcntA p a (ballS n lam) t < 2 * (Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0)).card := by
    rw [hsum, hcard]
    have e : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : (p - 1) * Averaging.pcnt (ballS n lam) t < (p - 1) * (2 * p ^ (n - 1)) :=
      Nat.mul_lt_mul_of_pos_left hpcN (by omega)
    have h2 : (p - 1) * (2 * p ^ (n - 1)) ≤ 2 * (p ^ n - 1) := by
      rw [e]
      zify [hp.pos, hone, Nat.one_le_iff_ne_zero.mpr (by positivity : p * p ^ (n - 1) ≠ 0)]
      nlinarith
    exact lt_of_lt_of_le h1 h2
  obtain ⟨a, ha, haz⟩ := exists_zero_of_sum_lt _ (fun a => pcntA p a (ballS n lam) t)
    (fun a _ => pcntA_zero_or_two p a htpos) hsumlt
  have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
  refine ⟨Lat p a htpos.ne', inferInstance, inferInstance, ?_,
    no_short_of_pcntA_zero p a hlam htpos hlt haz⟩
  rw [covolume_Lat p ha0 htpos.ne', abs_of_pos htpos, htn]
  exact div_self (by positivity)

/-- **Lemma 4 conclusion.** Statement A in dimension `n`, assuming the selection principle
`Selection n` (issue #12). -/
theorem exists_lattice_of_selection (hn : 2 ≤ n) (hsel : Selection n) :
    ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ (riemannZeta (n : ℂ)).re / (2 : ℝ) ^ (n - 1) ≤ A.packingDensity L := by
  obtain ⟨L, hd, hZ, h⟩ := attain hn hsel fun lam hlam h => family_exists hn hlam h
  exact ⟨L, hd, hZ, h⟩

end TuriMath.MinkowskiHlawka.Lemmas
