import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv

/-!
# Minkowski–Hlawka, Lemma 2 (issue #4): averaging over the mod-`p` lattice family

Pure integer-point counting in `Fin n → ℤ`, scaled by `1/t`.

* `cnt_limit` (Riemann sums): for `S ⊆ ℝⁿ` bounded, measurable, with null frontier (Jordan
  measurable) and star-shaped about `0` (true for balls), the number `cnt S t` of nonzero
  `x ∈ ℤⁿ` with `x / t ∈ S` satisfies `cnt S t / tⁿ → vol(S)` as `t → ∞` (real `t`).
  This is the hypothesis `h` of `primitive_limit` (Lemma 3, #5). Proof: Mathlib's
  `tendsto_card_div_pow_atTop_volume'`.
* The family: for a prime `p` and `a ∈ 𝔽ₚⁿ`, `Lam p a = {x ∈ ℤⁿ : x ≡ c·a (mod p) for some c}`.
  The scaled lattice is `t⁻¹ • Lam p a`. The sum over `a ≠ 0` of the number of points of a finite
  set `T ⊆ ℤⁿ` lying in `Lam p a` is `(p-1)·#{x ∈ T : x ≢ 0 mod p} + (pⁿ-1)·#{x ∈ T : x ≡ 0}`
  (`sum_card_family`). Consequences: `sum_cntA` (all nonzero points) and `sum_pcntA`
  (primitive points: exactly `(p-1)·pcnt S t`).
-/

namespace TuriMath.MinkowskiHlawka.Lemmas.Averaging

open MeasureTheory Filter Topology Pointwise

variable {n : ℕ}

/-- The real vector underlying an integer vector. -/
def castVec (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- Number of nonzero integer points `x` with `x / t ∈ S` (same as `Lemmas.cnt`). -/
noncomputable def cnt (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S}

section Limit

/-- Finiteness of the integer points of a bounded set, scaled. -/
theorem finite_pts {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t) :
    {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).mp hb
  set M : ℤ := ⌈R * t⌉
  refine (Set.finite_Icc (fun _ => -M) (fun _ => M)).subset fun x hx => ?_
  have h := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  have key : ∀ i, |(x i : ℝ)| ≤ R * t := by
    intro i
    have hi := (norm_le_pi_norm (t⁻¹ • castVec x) i).trans h
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht] at hi
    have := mul_le_mul_of_nonneg_left hi ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
    simpa [castVec, mul_comm] using this.trans_eq (mul_comm _ _)
  have hM : ∀ i, |(x i : ℝ)| ≤ M := fun i => (key i).trans (Int.le_ceil _)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.mp (hM i)).1
    show -M ≤ x i
    exact_mod_cast this
  · have := (abs_le.mp (hM i)).2
    show x i ≤ M
    exact_mod_cast this

/-- The lattice `ℤⁿ ⊂ ℝⁿ`. -/
noncomputable abbrev Zn (n : ℕ) : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

theorem mem_inv_smul_Zn {t : ℝ} (ht : 0 < t) (y : Fin n → ℝ) :
    y ∈ t⁻¹ • (Zn n : Set (Fin n → ℝ)) ↔ ∃ x : Fin n → ℤ, t⁻¹ • castVec x = y := by
  rw [Set.mem_inv_smul_set_iff₀ ht.ne', SetLike.mem_coe,
    Module.Basis.mem_span_iff_repr_mem (R := ℤ) (S := ℝ) (Pi.basisFun ℝ (Fin n))]
  constructor
  · intro h
    choose x hx using h
    refine ⟨x, ?_⟩
    funext i
    have := hx i
    simp [castVec] at this ⊢
    field_simp
    linarith
  · rintro ⟨x, rfl⟩ i
    refine ⟨x i, ?_⟩
    simp [castVec]
    field_simp

theorem card_inter_eq {S : Set (Fin n → ℝ)} {t : ℝ} (ht : 0 < t) :
    (Nat.card (S ∩ t⁻¹ • (Zn n : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) : ℕ) =
      Set.ncard {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S} := by
  have : S ∩ t⁻¹ • (Zn n : Set (Fin n → ℝ)) =
      (fun x : Fin n → ℤ => t⁻¹ • castVec x) '' {x | t⁻¹ • castVec x ∈ S} := by
    ext y
    constructor
    · rintro ⟨hy, hy2⟩
      obtain ⟨x, rfl⟩ := (mem_inv_smul_Zn ht y).mp hy2
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, (mem_inv_smul_Zn ht _).mpr ⟨x, rfl⟩⟩
  rw [this, Nat.card_coe_set_eq, Set.ncard_image_of_injective]
  · intro x y h
    funext i
    have := congrFun h i
    simp [castVec, ht.ne'] at this
    exact_mod_cast this

theorem cnt_le_card {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t) :
    cnt S t ≤ Set.ncard {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S} ∧
    Set.ncard {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S} ≤ cnt S t + 1 := by
  have hf := finite_pts hb ht
  have hf' : {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S}.Finite :=
    hf.subset fun x hx => hx.2
  constructor
  · exact Set.ncard_le_ncard (fun x hx => hx.2) hf
  · have : {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S} ⊆
        insert 0 {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S} := by
      intro x hx
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    refine (Set.ncard_le_ncard this (hf'.insert 0)).trans ?_
    exact (Set.ncard_insert_le _ _)

/-- **Riemann sums.** For a bounded Jordan-measurable `S` that is star-shaped about `0`
(monotone under dilation), `cnt S t / tⁿ → vol S`. -/
theorem cnt_limit {S : Set (Fin n → ℝ)} (hn : 1 ≤ n) (hb : Bornology.IsBounded S)
    (hm : MeasurableSet S) (hf : volume (frontier S) = 0)
    (hstar : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • S ⊆ y • S) :
    Tendsto (fun t : ℝ => (cnt S t : ℝ) / t ^ n) atTop (𝓝 (volume.real S)) := by
  have h := tendsto_card_div_pow_atTop_volume' S hb hm hf hstar
  simp only [Fintype.card_fin] at h
  have h0 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ n) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by omega : n ≠ 0)).inv_tendsto_atTop
  have h1 := h.sub h0
  rw [sub_zero] at h1
  have key : ∀ t : ℝ, 0 < t →
      (Nat.card (S ∩ t⁻¹ • (Zn n : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) : ℝ) / t ^ n - 1 / t ^ n
          ≤ (cnt S t : ℝ) / t ^ n ∧
      (cnt S t : ℝ) / t ^ n ≤
        (Nat.card (S ∩ t⁻¹ • (Zn n : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) : ℝ) / t ^ n := by
    intro t ht
    have hp : (0 : ℝ) < t ^ n := by positivity
    have hc := cnt_le_card hb ht
    rw [card_inter_eq ht]
    constructor
    · rw [← sub_div, div_le_div_iff_of_pos_right hp]
      have : ((Set.ncard {x : Fin n → ℤ | t⁻¹ • castVec x ∈ S} : ℕ) : ℝ) ≤ cnt S t + 1 := by
        exact_mod_cast hc.2
      linarith
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hc.1) hp.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (key t ht).1
  · filter_upwards [eventually_gt_atTop 0] with t ht using (key t ht).2

end Limit

section Family

variable (p : ℕ) [Fact p.Prime]

/-- Reduction mod `p` of an integer vector. -/
def red (x : Fin n → ℤ) : Fin n → ZMod p := fun i => (x i : ZMod p)

/-- The sublattice `{x ∈ ℤⁿ : x ≡ c • a (mod p) for some c}` of index `p^(n-1)` (for `a ≠ 0`). -/
def Lam (a : Fin n → ZMod p) : Set (Fin n → ℤ) := {x | ∃ c : ZMod p, red p x = c • a}

/-- gcd of the coordinates (same as `Lemmas.vgcd`). -/
def vgcd (x : Fin n → ℤ) : ℕ := Finset.univ.gcd fun i => (x i).natAbs

theorem red_ne_zero_of_vgcd {x : Fin n → ℤ} (h : vgcd x = 1) : red p x ≠ 0 := by
  intro h0
  have hd : ∀ i, (p : ℤ) ∣ x i := fun i => by
    have := congrFun h0 i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  have : p ∣ vgcd x := by
    apply Finset.dvd_gcd
    intro i _
    exact Int.natCast_dvd.mp (hd i)
  rw [h] at this
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp this)

/-- Number of `a ≠ 0` whose line contains the reduction `u ≠ 0` is `p - 1`. -/
theorem card_lines_nonzero {u : Fin n → ZMod p} (hu : u ≠ 0) :
    (Finset.univ.filter fun a : Fin n → ZMod p => a ≠ 0 ∧ ∃ c : ZMod p, u = c • a).card = p - 1 := by
  classical
  have : (Finset.univ.filter fun a : Fin n → ZMod p => a ≠ 0 ∧ ∃ c : ZMod p, u = c • a) =
      Finset.univ.image (fun c : (ZMod p)ˣ => ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • u) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨ha, c, hc⟩
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hu hc
      refine ⟨Units.mk0 c hc0, ?_⟩
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    · rintro ⟨c, rfl⟩
      refine ⟨?_, (c : ZMod p), ?_⟩
      · intro h0
        apply hu
        have := congrArg (fun v => (c : ZMod p) • v) h0
        simp only [smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul,
          smul_zero] at this
        exact this
      · rw [smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul]
  rw [this, Finset.card_image_of_injective, Finset.card_univ, ZMod.card_units]
  intro c d h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hh; push Not at hh; exact hu (funext hh)
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have := mul_right_cancel₀ hi this
  exact inv_injective (Units.ext this)

/-- Number of `a ≠ 0` whose line contains the reduction `0` is `pⁿ - 1`. -/
theorem card_lines_zero :
    (Finset.univ.filter fun a : Fin n → ZMod p => a ≠ 0 ∧ ∃ c : ZMod p, (0 : Fin n → ZMod p) = c • a).card
      = p ^ n - 1 := by
  classical
  have : (Finset.univ.filter fun a : Fin n → ZMod p => a ≠ 0 ∧ ∃ c : ZMod p, (0 : Fin n → ZMod p) = c • a)
      = Finset.univ.erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, by simp⟩⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

open Classical in
/-- **Family count.** For a finite `T ⊆ ℤⁿ`, summing over `a ≠ 0` the number of points of `T`
in `Lam p a`. -/
theorem sum_card_family (T : Finset (Fin n → ℤ)) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0),
        (T.filter fun x => x ∈ Lam p a).card =
      (p - 1) * (T.filter fun x => red p x ≠ 0).card +
        (p ^ n - 1) * (T.filter fun x => red p x = 0).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ x ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0),
      (if x ∈ Lam p a then 1 else 0) =
      (if red p x ≠ 0 then (p - 1) else 0) + (if red p x = 0 then (p ^ n - 1) else 0) := by
    intro x _
    rw [← Finset.card_filter, Finset.filter_filter]
    by_cases h : red p x = 0
    · have e := card_lines_zero (n := n) p
      simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true, zero_add]
      rw [← e]; congr 1; ext a; simp [Lam, h]
    · have e := card_lines_nonzero p h
      simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false, add_zero]
      rw [← e]; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lam, Set.mem_setOf_eq]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp

open Classical in
theorem ncard_eq_card_filter {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t)
    (Q : (Fin n → ℤ) → Prop) :
    Set.ncard {x : Fin n → ℤ | Q x ∧ t⁻¹ • castVec x ∈ S} =
      ((finite_pts hb ht).toFinset.filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

/-- Number of nonzero points of the scaled lattice `t⁻¹ • Lam p a` in `S`. -/
noncomputable def cntA (a : Fin n → ZMod p) (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | (x ≠ 0 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ S}

/-- Number of primitive (coordinate gcd `1`) points of `Lam p a` with `x / t ∈ S`. -/
noncomputable def pcntA (a : Fin n → ZMod p) (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a) ∧ t⁻¹ • castVec x ∈ S}

/-- Number of primitive integer points `x` with `x / t ∈ S` (same as `Lemmas.pcnt`). -/
noncomputable def pcnt (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | x ≠ 0 ∧ vgcd x = 1 ∧ t⁻¹ • castVec x ∈ S}

/-- Nonzero points `x / t ∈ S` with `x ≢ 0 mod p`, resp. `x ≡ 0 mod p`. -/
noncomputable def cntNd (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | (x ≠ 0 ∧ red p x ≠ 0) ∧ t⁻¹ • castVec x ∈ S}

noncomputable def cntDv (S : Set (Fin n → ℝ)) (t : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ S}

open Classical in
/-- **Averaging identity, primitive points.** `∑_{a ≠ 0} #(primitive points of t⁻¹ Lam p a in S)
= (p - 1) · #(primitive points of ℤⁿ in tS)`. -/
theorem sum_pcntA {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0), pcntA p a S t =
      (p - 1) * pcnt S t := by
  set T := (finite_pts hb ht).toFinset
  set T' := T.filter (fun x => x ≠ 0 ∧ vgcd x = 1) with hT'
  have h1 : ∀ a, pcntA p a S t = (T'.filter fun x => x ∈ Lam p a).card := by
    intro a
    unfold pcntA
    rw [ncard_eq_card_filter hb ht (fun x => x ≠ 0 ∧ vgcd x = 1 ∧ x ∈ Lam p a), hT',
      Finset.filter_filter]
    congr 1
    ext x; simp [T, and_assoc, Set.Finite.mem_toFinset]
  have h2 : pcnt S t = T'.card := by
    unfold pcnt
    rw [show {x : Fin n → ℤ | x ≠ 0 ∧ vgcd x = 1 ∧ t⁻¹ • castVec x ∈ S} =
        {x : Fin n → ℤ | (x ≠ 0 ∧ vgcd x = 1) ∧ t⁻¹ • castVec x ∈ S} by ext x; simp [and_assoc],
      ncard_eq_card_filter hb ht (fun x => x ≠ 0 ∧ vgcd x = 1), hT']
    congr 1
    ext x; simp [T]
  have h3 : T'.filter (fun x => red p x ≠ 0) = T' :=
    Finset.filter_true_of_mem fun x hx => red_ne_zero_of_vgcd p (Finset.mem_filter.mp hx).2.2
  have h4 : T'.filter (fun x => red p x = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    exact red_ne_zero_of_vgcd p (Finset.mem_filter.mp hx).2.2
  simp_rw [h1]
  rw [sum_card_family p T', h3, h4, h2]
  simp

open Classical in
/-- **Averaging identity, all nonzero points.**
`∑_{a ≠ 0} #(nonzero points of t⁻¹ Lam p a in S) = (p-1)·#{x ≢ 0 mod p} + (pⁿ-1)·#{x ≡ 0 mod p}`,
over nonzero `x ∈ ℤⁿ` with `x / t ∈ S`. -/
theorem sum_cntA {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0), cntA p a S t =
      (p - 1) * cntNd p S t + (p ^ n - 1) * cntDv p S t := by
  set T := (finite_pts hb ht).toFinset
  set T' := T.filter (fun x => x ≠ 0) with hT'
  have h1 : ∀ a, cntA p a S t = (T'.filter fun x => x ∈ Lam p a).card := by
    intro a
    unfold cntA
    rw [ncard_eq_card_filter hb ht (fun x => x ≠ 0 ∧ x ∈ Lam p a), hT', Finset.filter_filter]
    congr 1; ext x; simp [T]
  have h2 : cntNd p S t = (T'.filter fun x => red p x ≠ 0).card := by
    unfold cntNd
    rw [ncard_eq_card_filter hb ht (fun x => x ≠ 0 ∧ red p x ≠ 0), hT', Finset.filter_filter]
    congr 1; ext x; simp [T]
  have h3 : cntDv p S t = (T'.filter fun x => red p x = 0).card := by
    unfold cntDv
    rw [ncard_eq_card_filter hb ht (fun x => x ≠ 0 ∧ red p x = 0), hT', Finset.filter_filter]
    congr 1; ext x; simp [T]
  simp_rw [h1]
  rw [sum_card_family p T', h2, h3]

theorem cnt_eq_add {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {t : ℝ} (ht : 0 < t) :
    cnt S t = cntNd p S t + cntDv p S t := by
  have hf : {x : Fin n → ℤ | x ≠ 0 ∧ t⁻¹ • castVec x ∈ S}.Finite :=
    (finite_pts hb ht).subset fun x hx => hx.2
  have hd : Disjoint {x : Fin n → ℤ | (x ≠ 0 ∧ red p x ≠ 0) ∧ t⁻¹ • castVec x ∈ S}
      {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ S} := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
    exact h1 h2
  unfold cnt cntNd cntDv
  rw [← Set.ncard_union_eq hd (hf.subset fun x hx => ⟨hx.1.1, hx.2⟩)
    (hf.subset fun x hx => ⟨hx.1.1, hx.2⟩)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  by_cases h : red p x = 0 <;> simp [h]

/-- Points of `S` (inside the cube of radius `R`) are not divisible by `p` once `R t < p`. -/
theorem cntDv_eq_zero {S : Set (Fin n → ℝ)} {R : ℝ} (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ}
    (ht : 0 < t) (hRt : R * t < p) : cntDv p S t = 0 := by
  unfold cntDv
  rw [show {x : Fin n → ℤ | (x ≠ 0 ∧ red p x = 0) ∧ t⁻¹ • castVec x ∈ S} = ∅ from ?_]
  · simp
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx0, hxr⟩, hxS⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    have hd : (p : ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun hxr i)
    have hge : (p : ℤ) ≤ |x i| := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs _ _).mpr hd)
    have h1 := hS _ hxS i
    simp only [Pi.smul_apply, smul_eq_mul, castVec, abs_mul, abs_inv, abs_of_pos ht] at h1
    have h2 : |(x i : ℝ)| ≤ R * t := by
      have := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_comm] at this
    have h3 : (p : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast hge
    linarith

open Classical in
/-- If `S` lies in the cube of radius `R` and `R t < p`, then
`∑_{a ≠ 0} #(nonzero points of t⁻¹ Lam p a in S) = (p - 1) · cnt S t`. -/
theorem sum_cntA_of_lt {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S) {R : ℝ}
    (hS : ∀ y ∈ S, ∀ i, |y i| ≤ R) {t : ℝ} (ht : 0 < t) (hRt : R * t < p) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod p => a ≠ 0), cntA p a S t =
      (p - 1) * cnt S t := by
  rw [sum_cntA p hb ht, cnt_eq_add p hb ht, cntDv_eq_zero p hS ht hRt]
  simp

end Family

end TuriMath.MinkowskiHlawka.Lemmas.Averaging
