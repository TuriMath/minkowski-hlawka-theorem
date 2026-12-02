import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv
import Theorems.MinkowskiHlawka.Lemmas.Reduction

/-!
# Minkowski–Hlawka, Lemma 4 (issue #6): pairing `±v` and attainment

Lattice-intrinsic, interface-independent pieces:

* `IsPrimitive L w`: `w ∈ L`, `w ≠ 0`, and `w` is not a proper multiple `k • u` (`k ≥ 2`) of a
  lattice vector.
* `exists_primitive_le`: a nonzero `v ∈ L` is `k • w` with `w` primitive and `‖w‖ ≤ ‖v‖`.
  So a lattice with no primitive point in an open ball `B(0, lam)` has no nonzero point there.
* `IsPrimitive.neg`: primitive vectors come in `±` pairs (`w ≠ -w`), so a nonempty finite set of
  primitive points that is closed under `-` has at least 2 elements (`two_le_card_of_neg`).
* `exists_zero_of_sum_lt`: pigeonhole, an average `< 2` of counts in `{0} ∪ [2, ∞)` forces a `0`.
* `attain`: the passage from "every smaller constant" to the exact constant, **conditional on the
  compactness statement `Selection n`** (a Mahler-type selection principle, not in Mathlib).
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory

/-- `w` is a primitive vector of the lattice `L`. -/
def IsPrimitive {n : ℕ} (L : Submodule ℤ (E n)) (w : E n) : Prop :=
  w ∈ L ∧ w ≠ 0 ∧ ∀ u ∈ L, ∀ k : ℕ, w = k • u → k = 1

theorem IsPrimitive.neg {n : ℕ} {L : Submodule ℤ (E n)} {w : E n} (h : IsPrimitive L w) :
    IsPrimitive L (-w) := by
  obtain ⟨hw, hw0, hp⟩ := h
  refine ⟨L.neg_mem hw, neg_ne_zero.mpr hw0, fun u hu k hk => ?_⟩
  exact hp (-u) (L.neg_mem hu) k (by rw [smul_neg, ← hk, neg_neg])

theorem IsPrimitive.ne_neg {n : ℕ} {L : Submodule ℤ (E n)} {w : E n} (h : IsPrimitive L w) :
    w ≠ -w := by
  intro e
  apply h.2.1
  have : (2 : ℝ) • w = 0 := by
    calc (2 : ℝ) • w = w + w := two_smul ℝ w
      _ = 0 := by nth_rewrite 2 [e]; exact add_neg_cancel w
  simpa using this

/-- A nonempty finite set of primitive vectors closed under negation has at least two elements. -/
theorem two_le_card_of_neg {n : ℕ} {L : Submodule ℤ (E n)} (s : Finset (E n))
    (hs : ∀ w ∈ s, IsPrimitive L w) (hneg : ∀ w ∈ s, -w ∈ s) (hne : s.Nonempty) :
    2 ≤ s.card := by
  obtain ⟨w, hw⟩ := hne
  have : ({w, -w} : Finset (E n)).card = 2 := Finset.card_pair (hs w hw).ne_neg
  rw [← this]
  exact Finset.card_le_card (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hw
    · exact hneg _ hw)

/-- Every nonzero lattice vector is a multiple of a primitive one that is no longer. -/
theorem exists_primitive_le {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    {v : E n} (hv : v ∈ L) (hv0 : v ≠ 0) : ∃ w, IsPrimitive L w ∧ ‖w‖ ≤ ‖v‖ := by
  classical
  let T : Set (E n) := {u | u ∈ L ∧ ∃ k : ℕ, v = k • u} ∩ Metric.closedBall 0 ‖v‖
  have hfin : T.Finite := by
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    have hcl : IsClosed (L : Set (E n)) := (AddSubgroup.isClosed_of_discreteTopology : IsClosed (L.toAddSubgroup : Set (E n)))
    exact (Metric.finite_isBounded_inter_isClosed (s := (L : Set (E n)))
      DiscreteTopology.isDiscrete Metric.isBounded_closedBall hcl).subset
      (fun u hu => ⟨hu.2, hu.1.1⟩)
  have hvT : v ∈ T := ⟨⟨hv, 1, by simp⟩, by simp⟩
  obtain ⟨u, ⟨⟨huL, k0, hk0⟩, hub⟩, hmin⟩ := Set.exists_min_image T norm hfin ⟨v, hvT⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hk0; exact hv0 hk0
  have hk0pos : 1 ≤ k0 := by
    rcases Nat.eq_zero_or_pos k0 with rfl | h
    · simp at hk0; exact absurd hk0 hv0
    · exact h
  refine ⟨u, ⟨huL, hu0, fun w hw j hj => ?_⟩, by simpa using hub⟩
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hu0 hj
  have hvw : v = (k0 * j) • w := by rw [mul_smul, ← hj]; exact hk0
  have hwk : 1 ≤ k0 * j := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnorm : ‖v‖ = ((k0 * j : ℕ) : ℝ) * ‖w‖ := by
    rw [hvw, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hwT : w ∈ T := by
    refine ⟨⟨hw, k0 * j, hvw⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    have : (1 : ℝ) ≤ ((k0 * j : ℕ) : ℝ) := by exact_mod_cast hwk
    nlinarith [norm_nonneg w]
  have h1 := hmin w hwT
  have hnu : ‖u‖ = (j : ℝ) * ‖w‖ := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  by_contra hj1
  have : (2 : ℝ) ≤ j := by
    have : 2 ≤ j := by omega
    exact_mod_cast this
  nlinarith [norm_nonneg w]

/-- No primitive point in a ball implies no nonzero point in it. -/
theorem no_nonzero_of_no_primitive {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] {lam : ℝ}
    (h : ∀ w, IsPrimitive L w → lam ≤ ‖w‖) : ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖ := by
  intro v hv hv0
  obtain ⟨w, hw, hle⟩ := exists_primitive_le L hv hv0
  exact (h w hw).trans hle

/-- Pigeonhole: counts in `{0} ∪ [2, ∞)` with sum `< 2 * card` have a zero. -/
theorem exists_zero_of_sum_lt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i = 0 ∨ 2 ≤ f i) (hlt : ∑ i ∈ s, f i < 2 * s.card) :
    ∃ i ∈ s, f i = 0 := by
  by_contra h
  push Not at h
  have : ∑ i ∈ s, 2 ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum fun i hi => (hf i hi).resolve_left (h i hi)
  simp at this
  omega

/-- The compactness (Mahler-type selection) statement needed for attainment: if for every `ε > 0`
there is a covolume-1 lattice with minimum `≥ lam - ε`, then there is one with minimum `≥ lam`. -/
def Selection (n : ℕ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    (∀ ε : ℝ, 0 < ε → ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ ∀ v ∈ L, v ≠ 0 → lam - ε ≤ ‖v‖) →
    ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖

theorem zeta_re_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (riemannZeta (n : ℂ)).re := by
  rw [zeta_eq n hn]
  unfold B.zetaR
  have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ n := by
    have := (Real.summable_one_div_nat_pow (p := n)).mpr (by omega)
    exact (summable_nat_add_iff 1).mpr this |>.congr fun k => by push_cast; rfl
  exact hs.tsum_pos (fun k => by positivity) 0 (by positivity)

/-- **Attainment.** If for every `lam` with `vol(B_1) lam^n < 2 ζ(n)` there is a covolume-1 lattice
with no nonzero vector of norm `< lam` (this is what the averaging lemmas give), and `Selection n`
holds, then there is a lattice with `Δ ≥ ζ(n) / 2^(n-1)` exactly. -/
theorem attain {n : ℕ} (hn : 2 ≤ n) (hsel : Selection n)
    (hfam : ∀ lam : ℝ, 0 < lam →
      (volume (Metric.ball (0 : E n) 1)).toReal * lam ^ n < 2 * (riemannZeta (n : ℂ)).re →
      ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        ZLattice.covolume L = 1 ∧ ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖) :
    ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      (riemannZeta (n : ℂ)).re / (2 : ℝ) ^ (n - 1) ≤ A.packingDensity L := by
  set V := (volume (Metric.ball (0 : E n) 1)).toReal with hV
  have hVpos : 0 < V := unitBall_volume_pos n
  set z := (riemannZeta (n : ℂ)).re with hz
  have hzpos : 0 < z := zeta_re_pos hn
  set lam : ℝ := (2 * z / V) ^ ((1 : ℝ) / n) with hlam
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  have hlamn : lam ^ n = 2 * z / V := by
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  have hVl : V * lam ^ n = 2 * z := by rw [hlamn]; field_simp
  obtain ⟨L, hd, hZ, hcov, hmin⟩ := hsel lam hlam_pos (fun ε hε => by
    set l' := max (lam - ε) (lam / 2) with hl'
    have hl'pos : 0 < l' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hl'lt : l' < lam := max_lt (by linarith) (by linarith)
    have hlt : V * l' ^ n < 2 * z := by
      rw [← hVl]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl'lt hl'pos.le (by omega)) hVpos
    obtain ⟨L, hd, hZ, hc, hm⟩ := hfam l' hl'pos hlt
    exact ⟨L, hd, hZ, hc, fun v hv hv0 => (le_max_left _ _).trans (hm v hv hv0)⟩)
  exact ⟨L, hd, hZ, reduction_zeta hn L hcov hlam_pos.le hmin hVl.ge⟩

end TuriMath.MinkowskiHlawka.Lemmas
