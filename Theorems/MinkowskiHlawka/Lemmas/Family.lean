import Mathlib
import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Equiv
import Theorems.MinkowskiHlawka.Lemmas.Averaging

/-!
# Minkowski–Hlawka, Lemma 4 (issue #6): the lattices `t⁻¹ Lam p a` inside `E n`

For a prime `p`, `a ≠ 0` in `𝔽ₚⁿ` and `t > 0`, `Lat p a t ⊆ E n` is the image of
`Lam p a ⊆ ℤⁿ` under `x ↦ t⁻¹ x`. It is a full-rank lattice of covolume `p^(n-1) / t^n`.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas.Family

open MeasureTheory Averaging

variable {n : ℕ}

/-- The embedding `x ↦ t⁻¹ x` of `ℤⁿ` into `E n`. -/
noncomputable def phi (t : ℝ) : (Fin n → ℤ) →+ E n where
  toFun x := ∑ i, (x i) • (t⁻¹ • EuclideanSpace.single i (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

theorem phi_apply (t : ℝ) (x : Fin n → ℤ) (j : Fin n) : (phi t x) j = t⁻¹ * x j := by
  simp [phi, Finset.sum_apply, Pi.single_apply]

theorem phi_eq_toLp (t : ℝ) (x : Fin n → ℤ) :
    phi t x = WithLp.toLp 2 (t⁻¹ • castVec x) := by
  ext j; rw [phi_apply]; simp [castVec]

theorem phi_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (phi (n := n) t) := by
  intro x y h
  funext j
  have := congrArg (fun v : E n => v j) h
  simp only [phi_apply] at this
  have := mul_left_cancel₀ (inv_ne_zero ht) this
  exact_mod_cast this

/-- The ℝ-basis `t⁻¹ e_i` of `E n`. -/
noncomputable def basis2 {t : ℝ} (ht : t ≠ 0) : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul (fun _ => Units.mk0 t⁻¹ (inv_ne_zero ht))

theorem basis2_apply {t : ℝ} (ht : t ≠ 0) (i : Fin n) :
    basis2 ht i = t⁻¹ • EuclideanSpace.single i (1 : ℝ) := by
  rw [basis2, Module.Basis.unitsSMul_apply]
  simp

/-- `t⁻¹ ℤⁿ`. -/
noncomputable def L2 {t : ℝ} (ht : t ≠ 0) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range (basis2 ht))

theorem mem_L2 {t : ℝ} (ht : t ≠ 0) (y : E n) : y ∈ L2 ht ↔ ∃ x, phi t x = y := by
  constructor
  · intro hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [basis2_apply]
      simp [phi, Pi.single_apply]
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add _ _ _⟩
    · rintro k _ _ ⟨x, rfl⟩
      exact ⟨k • x, map_zsmul _ _ _⟩
  · rintro ⟨x, rfl⟩
    simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← basis2_apply ht]
    exact Submodule.subset_span ⟨i, rfl⟩

theorem L2_toAddSubgroup {t : ℝ} (ht : t ≠ 0) :
    (L2 (n := n) ht).toAddSubgroup = AddSubgroup.map (phi (n := n) t) ⊤ := by
  ext y
  simp [mem_L2 ht]


section Mod

variable (p : ℕ) [Fact p.Prime]

/-- Reduction mod `p` as a group homomorphism. -/
def redHom : (Fin n → ℤ) →+ (Fin n → ZMod p) where
  toFun := red p
  map_zero' := by ext; simp [red]
  map_add' x y := by ext; simp [red]

theorem redHom_surjective : Function.Surjective (redHom (n := n) p) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x, by ext i; simp [redHom, red, hx]⟩

/-- The line spanned by `a` in `𝔽ₚⁿ`, as an additive subgroup. -/
def line (a : Fin n → ZMod p) : AddSubgroup (Fin n → ZMod p) :=
  (LinearMap.range (LinearMap.toSpanSingleton (ZMod p) (Fin n → ZMod p) a)).toAddSubgroup

theorem mem_line {a y : Fin n → ZMod p} : y ∈ line p a ↔ ∃ c : ZMod p, c • a = y := by
  simp [line, LinearMap.mem_range]

theorem card_line {a : Fin n → ZMod p} (ha : a ≠ 0) : Nat.card (line p a) = p := by
  have hs : (line p a : Set (Fin n → ZMod p)) = Set.range (fun c : ZMod p => c • a) := by
    ext y; simp [mem_line]
  have hinj : Function.Injective (fun c : ZMod p => c • a) := by
    intro c d h
    have : (c - d) • a = 0 := by simpa [sub_smul, sub_eq_zero] using h
    rcases smul_eq_zero.mp this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 ha
  show Nat.card (line p a : Set (Fin n → ZMod p)) = p
  rw [hs, Nat.card_range_of_injective hinj, Nat.card_zmod]

/-- `Lam p a` as an additive subgroup of `ℤⁿ`. -/
def LamAdd (a : Fin n → ZMod p) : AddSubgroup (Fin n → ℤ) := (line p a).comap (redHom p)

theorem mem_LamAdd {a : Fin n → ZMod p} {x : Fin n → ℤ} : x ∈ LamAdd p a ↔ x ∈ Lam p a := by
  simp only [LamAdd, AddSubgroup.mem_comap, mem_line, Lam, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩

theorem index_LamAdd {a : Fin n → ZMod p} (ha : a ≠ 0) : (LamAdd p a).index = p ^ (n - 1) := by
  rw [LamAdd, AddSubgroup.index_comap_of_surjective _ (redHom_surjective p)]
  have h := AddSubgroup.card_mul_index (line p a)
  rw [card_line p ha, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact absurd (Subsingleton.elim a 0) ha
    · exact ⟨n - 1, by omega⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  rw [pow_succ'] at h
  exact Nat.eq_of_mul_eq_mul_left hp h

end Mod

instance (t : ℝ) (ht : t ≠ 0) : DiscreteTopology (L2 (n := n) ht) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (basis2 ht))))

instance (t : ℝ) (ht : t ≠ 0) : IsZLattice ℝ (L2 (n := n) ht) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (basis2 ht))))

theorem covolume_L2 {t : ℝ} (ht : t ≠ 0) : ZLattice.covolume (L2 (n := n) ht) = (|t| ^ n)⁻¹ := by
  have hfd := ZSpan.isAddFundamentalDomain (basis2 ht) (volume : Measure (E n))
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (L2 ht) volume hfd,
    ZSpan.measureReal_fundamentalDomain (basis2 ht) volume
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simp [OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped]
  rw [h1, mul_one, basis2, Module.Basis.det_unitsSMul_self]
  simp [Finset.prod_const, abs_inv]

variable (p : ℕ) [Fact p.Prime]

/-- The lattice `t⁻¹ Lam p a` in `E n`. -/
noncomputable def Lat (a : Fin n → ZMod p) {t : ℝ} (_ht : t ≠ 0) : Submodule ℤ (E n) :=
  (AddSubgroup.map (phi t) (LamAdd p a)).toIntSubmodule

theorem mem_Lat {a : Fin n → ZMod p} {t : ℝ} (ht : t ≠ 0) (y : E n) :
    y ∈ Lat p a ht ↔ ∃ x ∈ Lam p a, phi t x = y := by
  change y ∈ AddSubgroup.map (phi t) (LamAdd p a) ↔ _
  rw [AddSubgroup.mem_map]
  simp only [mem_LamAdd]

theorem Lat_le {a : Fin n → ZMod p} {t : ℝ} (ht : t ≠ 0) : Lat p a ht ≤ L2 ht := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := (mem_Lat p ht y).mp hy
  exact (mem_L2 ht _).mpr ⟨x, rfl⟩

instance (a : Fin n → ZMod p) {t : ℝ} (ht : t ≠ 0) : DiscreteTopology (Lat p a ht) :=
  DiscreteTopology.of_subset (s := (L2 (n := n) ht : Set (E n))) (inferInstanceAs (DiscreteTopology (L2 (n := n) ht))) (Lat_le p ht)

theorem mul_basis_mem_Lat (a : Fin n → ZMod p) {t : ℝ} (ht : t ≠ 0) (i : Fin n) :
    (p : ℤ) • basis2 ht i ∈ Lat p a ht := by
  rw [mem_Lat]
  refine ⟨(p : ℤ) • Pi.single i 1, ⟨0, ?_⟩, ?_⟩
  · ext j
    simp [red, Pi.single_apply]
  · rw [map_zsmul, basis2_apply]
    simp [phi, Pi.single_apply]

instance (a : Fin n → ZMod p) {t : ℝ} (ht : t ≠ 0) : IsZLattice ℝ (Lat p a ht) where
  span_top := by
    rw [eq_top_iff, ← (basis2 ht).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h := Submodule.subset_span (R := ℝ) (mul_basis_mem_Lat p a ht i)
    have := Submodule.smul_mem _ ((p : ℝ)⁻¹) h
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at this
    simpa [hp] using this

theorem covolume_Lat {a : Fin n → ZMod p} (ha : a ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ZLattice.covolume (Lat p a ht) = (p : ℝ) ^ (n - 1) / |t| ^ n := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' (Lat p a ht) (L2 ht) (Lat_le p ht)
  have hri : (Lat p a ht).toAddSubgroup.relIndex (L2 ht).toAddSubgroup = p ^ (n - 1) := by
    rw [L2_toAddSubgroup]
    have : (Lat p a ht).toAddSubgroup = AddSubgroup.map (phi t) (LamAdd p a) := rfl
    rw [this, AddSubgroup.relIndex_map_map_of_injective _ _ (phi_injective ht),
      AddSubgroup.relIndex_top_right, index_LamAdd p ha]
  rw [hri, covolume_L2] at h
  have hpos : (0 : ℝ) < |t| ^ n := by positivity
  rw [div_inv_eq_mul] at h
  push_cast at h
  rw [div_eq_mul_inv, ← h]
  field_simp

end TuriMath.MinkowskiHlawka.Lemmas.Family
