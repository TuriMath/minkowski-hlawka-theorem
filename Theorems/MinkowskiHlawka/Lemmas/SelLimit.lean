import Mathlib
import Theorems.MinkowskiHlawka.Equiv

/-!
# Mahler selection (issue #12), part 2: determinants, spans and the limit lattice

* `detE β`: determinant of the vectors `β 0, …, β (n-1)` in the standard basis; continuous in `β`.
* `covolume_span`: `covol (span_ℤ b) = |detE b|` for an `ℝ`-basis `b` of `E n`.
* `limit_lattice`: if `ℓ k → ℓ∞` are tuples with `|detE (ℓ k)| = 1` whose `ℤ`-combinations have
  no nonzero vector of norm `< lam - ε k`, with `ε k → 0`, then `span_ℤ ℓ∞` is a covolume-1
  lattice with no nonzero vector of norm `< lam`.
* `exists_subseq`: a bounded sequence with finitely many "types" has a convergent subsequence of
  constant type.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory Filter Topology

variable {n : ℕ}

/-- Determinant of `n` vectors of `E n` in the standard basis. -/
noncomputable def detE (β : Fin n → E n) : ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det β

theorem detE_eq (β : Fin n → E n) : detE β = (Matrix.of fun i j => (β j) i).det := by
  rw [detE, Module.Basis.det_apply]
  rfl

theorem continuous_detE : Continuous (detE (n := n)) := by
  have : detE (n := n) = fun β => (Matrix.of fun i j => (β j) i).det := funext detE_eq
  rw [this]
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  exact (PiLp.continuous_apply 2 _ i).comp (continuous_apply j)

/-- The covolume of the `ℤ`-span of an `ℝ`-basis. -/
theorem covolume_span (b : Module.Basis (Fin n) ℝ (E n)) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |detE b| := by
  have hfd := ZSpan.isAddFundamentalDomain b (volume : Measure (E n))
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (Submodule.span ℤ (Set.range b)) volume hfd,
    ZSpan.measureReal_fundamentalDomain b volume (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simp [OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped]
  rw [h1, mul_one]
  rfl


/-- The basis given by `n` independent vectors. -/
noncomputable def basisOf {β : Fin n → E n} (hli : LinearIndependent ℝ β) :
    Module.Basis (Fin n) ℝ (E n) :=
  Module.Basis.mk hli (by
    rw [hli.span_eq_top_of_card_eq_finrank' (by simp)])

theorem coe_basisOf {β : Fin n → E n} (hli : LinearIndependent ℝ β) : ⇑(basisOf hli) = β := by
  simp [basisOf]

/-- A tuple with nonzero determinant is an `ℝ`-basis. -/
theorem linearIndependent_span_top_of_detE {ℓ : Fin n → E n} (h : detE ℓ ≠ 0) :
    LinearIndependent ℝ ℓ ∧ Submodule.span ℝ (Set.range ℓ) = ⊤ := by
  rw [Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  exact isUnit_iff_ne_zero.mpr h

/-- The limit lattice. -/
theorem limit_lattice {lam : ℝ} {ℓ : ℕ → Fin n → E n} {ℓ' : Fin n → E n}
    (hlim : Tendsto ℓ atTop (𝓝 ℓ')) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hdet : ∀ k, |detE (ℓ k)| = 1)
    (hmin : ∀ k (c : Fin n → ℤ), ∑ j, c j • ℓ k j ≠ 0 → lam - ε k ≤ ‖∑ j, c j • ℓ k j‖) :
    ∃ (L : Submodule ℤ (E n)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ ∀ v ∈ L, v ≠ 0 → lam ≤ ‖v‖ := by
  classical
  have hd : |detE ℓ'| = 1 := by
    have h1 : Tendsto (fun k => |detE (ℓ k)|) atTop (𝓝 |detE ℓ'|) :=
      ((continuous_detE.tendsto ℓ').comp hlim).abs
    have h2 : Tendsto (fun k => |detE (ℓ k)|) atTop (𝓝 1) := by
      simp [hdet]
    exact tendsto_nhds_unique h1 h2
  have hne : detE ℓ' ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  obtain ⟨hli, hsp⟩ := linearIndependent_span_top_of_detE hne
  let b : Module.Basis (Fin n) ℝ (E n) := Module.Basis.mk hli (by rw [hsp])
  have hb : ⇑b = ℓ' := by simp [b]
  refine ⟨Submodule.span ℤ (Set.range b), inferInstance, inferInstance, ?_, ?_⟩
  · rw [covolume_span, hb, hd]
  · intro v hv hv0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
    rw [hb] at hv0 ⊢
    have hconv : Tendsto (fun k => ∑ j, c j • ℓ k j) atTop (𝓝 (∑ j, c j • ℓ' j)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      exact (tendsto_pi_nhds.mp hlim j).const_smul (c j)
    have hev : ∀ᶠ k in atTop, ∑ j, c j • ℓ k j ≠ 0 := hconv.eventually_ne hv0
    have h1 : Tendsto (fun k => lam - ε k) atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).sub hε
    have h2 : Tendsto (fun k => ‖∑ j, c j • ℓ k j‖) atTop (𝓝 ‖∑ j, c j • ℓ' j‖) := hconv.norm
    exact le_of_tendsto_of_tendsto h1 h2 (hev.mono fun k hk => hmin k c hk)

/-- A bounded sequence with finitely many types has a convergent subsequence of constant type. -/
theorem exists_subseq {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [Finite Y]
    {K : Set X} (hK : IsCompact K) (x : ℕ → X) (hx : ∀ k, x k ∈ K) (t : ℕ → Y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∃ y, ∀ m, t (ψ m) = y) ∧ ∃ a ∈ K, Tendsto (x ∘ ψ) atTop (𝓝 a) := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber t
  have hinf : (Set.ofPred fun k => t k = y).Infinite := by
    have : (t ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
    exact this
  let e := Nat.nth fun k => t k = y
  have he : StrictMono e := Nat.nth_strictMono hinf
  have hte : ∀ m, t (e m) = y := fun m => Nat.nth_mem_of_infinite hinf m
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := x ∘ e) fun m => hx _
  exact ⟨e ∘ φ, he.comp hφ, ⟨y, fun m => hte _⟩, a, haK, hlim⟩

end TuriMath.MinkowskiHlawka.Lemmas
