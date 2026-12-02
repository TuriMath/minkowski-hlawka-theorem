import Mathlib

/-!
# Minkowski–Hlawka theorem: statement A (Noether)

Source (Wikipedia, "Minkowski–Hlawka theorem", quoted in TuriMath/minkowski-hlawka-theorem#1):
> there is a lattice in Euclidean space of dimension `n`, such that the corresponding best packing
> of hyperspheres with centres at the lattice points has density `Δ` satisfying
> `Δ ≥ ζ(n) / 2^(n-1)`, with `ζ` the Riemann zeta function. (Dimension `n > 1`.)
-/

namespace TuriMath.MinkowskiHlawka.A

open MeasureTheory

/-- Radius of the best packing of equal open balls centred at the points of `L`: the supremum of
all radii `r` for which the balls `ball x r`, `x ∈ L`, are pairwise disjoint. For a lattice this is
half the length of a shortest nonzero vector (the supremum is attained). Radii `r ≤ 0` give empty
balls and are in the set, so the set is nonempty; it is bounded above once `L ≠ 0`. -/
noncomputable def packingRadius {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (Metric.ball x r) (Metric.ball y r)}

/-- Density of the lattice packing with balls of radius `packingRadius L` centred at the points
of `L`: one ball per fundamental domain, so `vol(ball) / covol(L)`. -/
noncomputable def packingDensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (packingRadius L))).toReal /
    ZLattice.covolume L

/-- **Minkowski–Hlawka theorem.**

Mapping from the source quote:
* "dimension `n > 1`"                         ↦ `∀ n : ℕ, 2 ≤ n → …` (ℕ: a dimension is a natural number).
* "Euclidean space of dimension `n`"         ↦ `EuclideanSpace ℝ (Fin n)` (Euclidean norm; `volume` is Lebesgue measure).
* "there is a lattice"                        ↦ `∃ L : Submodule ℤ _, DiscreteTopology L ∧ IsZLattice ℝ L`
                                                (Mathlib's full-rank lattice: discrete subgroup spanning the space).
* "best packing of hyperspheres with centres
   at the lattice points"                     ↦ `packingRadius L`: sup of radii with pairwise disjoint balls at lattice points.
* "has density `Δ`"                           ↦ `packingDensity L = vol(ball of that radius) / ZLattice.covolume L`.
* "`Δ ≥ ζ(n) / 2^(n-1)`"                      ↦ `(riemannZeta n).re / 2 ^ (n - 1) ≤ packingDensity L`
                                                (`riemannZeta` is ℂ-valued; at a real `n ≥ 2` it is real, so `.re` loses nothing).

Choices: density is the standard closed form `vol(ball)/covol` for a lattice packing (as in the
issue's notes), not the limit of covered volume fraction; `2 ^ (n - 1)` is a real power with
natural exponent, and `n - 1` is exact since `n ≥ 2`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      (riemannZeta (n : ℂ)).re / (2 : ℝ) ^ (n - 1) ≤ packingDensity L

/-! ## Sanity section

The hypotheses can hold together: in dimension `n = 2`, the integer span of the standard basis of
`EuclideanSpace ℝ (Fin 2)` (i.e. `ℤ²`) is discrete and a full-rank lattice. -/

example : ∃ n : ℕ, 2 ≤ n ∧
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L), IsZLattice ℝ L :=
  ⟨2, le_rfl, Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis),
    inferInstance, inferInstance⟩

/-- The zeta term is the real number we expect: `ζ(2) = π²/6`. -/
example : (riemannZeta ((2 : ℕ) : ℂ)).re = Real.pi ^ 2 / 6 := by
  rw [Nat.cast_ofNat, riemannZeta_two]
  norm_cast

/-- The packing radius is the half-distance cut-off: for `ℤ²` a radius of `1/2` is admissible
(open balls of radius `1/2` around distinct integer points are disjoint). -/
example : (1 / 2 : ℝ) ∈ {r : ℝ | ∀ x ∈ Submodule.span ℤ
    (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis), ∀ y ∈ Submodule.span ℤ
    (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis), x ≠ y →
      Disjoint (Metric.ball x r) (Metric.ball y r)} := by
  intro x hx y hy hxy
  apply Metric.ball_disjoint_ball
  have hz : x - y ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) :=
    sub_mem hx hy
  rw [Module.Basis.mem_span_iff_repr_mem] at hz
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨i, hi⟩ : ∃ i, (x - y) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext i; simpa using h i)
  obtain ⟨k, hk⟩ := hz i
  simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr] at hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hi hk.symm
  have h1 : (1 : ℝ) ≤ |(x - y) i| := by
    rw [← hk]; simp only [algebraMap_int_eq, eq_intCast]
    exact_mod_cast Int.one_le_abs hk0
  have h2 : |(x - y) i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  rw [dist_eq_norm]; linarith

end TuriMath.MinkowskiHlawka.A
