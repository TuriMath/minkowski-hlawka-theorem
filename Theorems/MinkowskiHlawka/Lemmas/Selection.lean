import Mathlib
import Theorems.MinkowskiHlawka.Lemmas.Pairing
import Theorems.MinkowskiHlawka.Lemmas.SelCount
import Theorems.MinkowskiHlawka.Lemmas.SelLimit

/-!
# Mahler selection (issue #12): `Selection n`

Proof of `MinkowskiHlawka.Selection n` (attainment half of #6), the special case of Mahler's
compactness theorem we need:

1. `SelCount.lean`: a covolume-1 lattice with minimum `≥ r` has `n` independent vectors of norm
   `≤ C(n, r)` (multi-point Blichfeldt + packing near a hyperplane).
2. here: those vectors span a sublattice of bounded index, so `L ⊆ (1/M) span β` with `M` a
   fixed factorial; finitely many such lattices in the `β`-coordinates, so a subsequence has
   constant coordinate lattice and bounded `ℤ`-generating `n`-tuples `ℓ k`.
3. `SelLimit.lean`: compactness and `limit_lattice`.
-/

namespace TuriMath.MinkowskiHlawka.Lemmas

open MeasureTheory Filter Topology

variable {n : ℕ}

/-- A lattice vector times a bounded factorial has integer coordinates in a bounded-determinant
independent family of lattice vectors. -/
theorem coords_denominator (D : ℝ) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1) {β : Fin n → E n} (hli : LinearIndependent ℝ β)
    (hβ : ∀ i, β i ∈ L) (hD : |detE β| ≤ D) :
    ∀ x ∈ L, ∃ z : Fin n → ℤ, ((⌈D⌉₊).factorial : ℤ) • x = ∑ i, z i • β i := by
  classical
  let b : Module.Basis (Fin n) ℝ (E n) := basisOf hli
  have hb : ⇑b = β := coe_basisOf hli
  have hML : Submodule.span ℤ (Set.range b) ≤ L := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [hb]; exact hβ i
  have h := ZLattice.covolume_div_covolume_eq_relIndex' (Submodule.span ℤ (Set.range b)) L hML
  rw [hcov, covolume_span, div_one] at h
  have hdet : detE b = detE β := by rw [hb]
  rw [hdet] at h
  have hpos := ZLattice.covolume_pos (Submodule.span ℤ (Set.range b))
  rw [covolume_span, hdet] at hpos
  set N := (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup with hN
  have hNle : N ≤ ⌈D⌉₊ := by
    have : (N : ℝ) ≤ ⌈D⌉₊ := by rw [← h]; exact hD.trans (Nat.le_ceil D)
    exact_mod_cast this
  have hN0 : N ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; rw [h] at hpos; exact lt_irrefl _ hpos
  have hdvd : N ∣ (⌈D⌉₊).factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hN0) hNle
  intro x hx
  have hmem := AddSubgroup.nsmul_relIndex_mem (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (K := L.toAddSubgroup) (g := x) hx
  obtain ⟨c, hc⟩ := hdvd
  have e : ((⌈D⌉₊).factorial : ℤ) • x = (c : ℤ) • (N • x) := by
    rw [hc, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]; push_cast; ring_nf
  have hM : ((⌈D⌉₊).factorial : ℤ) • x ∈ Submodule.span ℤ (Set.range b) := by
    rw [e]; exact Submodule.smul_mem _ _ hmem
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hM
  exact ⟨z, by rw [← hz, hb]⟩


/-- `z ↦ (1/M) ∑ z_i b_i`. -/
noncomputable def evHom (M : ℕ) (b : Fin n → E n) : (Fin n → ℤ) →+ E n :=
  AddMonoidHom.mk' (fun z => (M : ℝ)⁻¹ • ∑ i, (z i : ℝ) • b i) (by
    intro z z'
    simp [add_smul, Finset.sum_add_distrib, smul_add])

theorem evHom_apply (M : ℕ) (b : Fin n → E n) (z : Fin n → ℤ) :
    evHom M b z = (M : ℝ)⁻¹ • ∑ i, (z i : ℝ) • b i := rfl

theorem evHom_injective {M : ℕ} (hM : M ≠ 0) {b : Fin n → E n} (hli : LinearIndependent ℝ b) :
    Function.Injective (evHom M b) := by
  intro z z' h
  rw [evHom_apply, evHom_apply] at h
  have hM' : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hM)
  have h2 := smul_right_injective _ hM' h
  have h3 : ∑ i, ((z i : ℝ) - z' i) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [h2, sub_self]
  have := Fintype.linearIndependent_iff.mp hli _ h3
  ext i
  have := this i
  exact_mod_cast sub_eq_zero.mp this

theorem evHom_mul_mem {M : ℕ} (hM : M ≠ 0) {b : Fin n → E n} {L : Submodule ℤ (E n)}
    (hb : ∀ i, b i ∈ L) (w : Fin n → ℤ) : evHom M b ((M : ℤ) • w) ∈ L := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have : evHom M b ((M : ℤ) • w) = ∑ i, w i • b i := by
    rw [evHom_apply]
    have : ∑ i, (((M : ℤ) • w) i : ℝ) • b i = (M : ℝ) • ∑ i, w i • b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_smul]
      rw [← Int.cast_smul_eq_zsmul ℝ]
    rw [this, smul_smul, inv_mul_cancel₀ hM', one_smul]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

/-- The coordinate lattice of `L` in the family `b`, as a subgroup of `ℤⁿ` (scaled by `M`). -/
noncomputable def Zlat (M : ℕ) (b : Fin n → E n) (L : Submodule ℤ (E n)) : AddSubgroup (Fin n → ℤ) :=
  L.toAddSubgroup.comap (evHom M b)

theorem mem_Zlat {M : ℕ} {b : Fin n → E n} {L : Submodule ℤ (E n)} {z : Fin n → ℤ} :
    z ∈ Zlat M b L ↔ evHom M b z ∈ L := Iff.rfl

/-- Reduction mod `M`. -/
def redHom (M : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod M) :=
  AddMonoidHom.mk' (fun z i => (z i : ZMod M)) (by intro z z'; ext i; simp)

theorem Zlat_eq_comap {M : ℕ} (hM : M ≠ 0) {b : Fin n → E n} {L : Submodule ℤ (E n)}
    (hb : ∀ i, b i ∈ L) :
    Zlat M b L = ((Zlat M b L).map (redHom M)).comap (redHom M) := by
  ext z
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map]
  constructor
  · intro hz; exact ⟨z, hz, rfl⟩
  · rintro ⟨z', hz', hzz⟩
    have hdvd : ∀ i, (M : ℤ) ∣ z i - z' i := by
      intro i
      have := congrFun hzz i
      simp only [redHom, AddMonoidHom.mk'_apply] at this
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
    choose w hw using hdvd
    have : z = z' + (M : ℤ) • w := by
      ext i; have := hw i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    rw [this, mem_Zlat, map_add]
    exact L.add_mem hz' (evHom_mul_mem hM hb w)


/-- From a sequence of covolume-1 lattices with minimum `≥ r`, a subsequence with bounded
`ℤ`-generating `n`-tuples converging to a limit tuple. -/
theorem bounded_generators (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (L : ℕ → Submodule ℤ (E n))
    [∀ k, DiscreteTopology (L k)] [∀ k, IsZLattice ℝ (L k)]
    (hcov : ∀ k, ZLattice.covolume (L k) = 1) (hmin : ∀ k, ∀ v ∈ L k, v ≠ 0 → r ≤ ‖v‖) :
    ∃ (ψ : ℕ → ℕ) (ℓ : ℕ → Fin n → E n) (ℓ' : Fin n → E n), StrictMono ψ ∧
      (∀ m, Submodule.span ℤ (Set.range (ℓ m)) = L (ψ m)) ∧ Tendsto ℓ atTop (𝓝 ℓ') := by
  classical
  obtain ⟨C, hC⟩ := exists_bounded_indep hn hr
  have hex : ∀ k, ∃ β : Fin n → E n, LinearIndependent ℝ β ∧ (∀ i, β i ∈ L k) ∧ ∀ i, ‖β i‖ ≤ C :=
    fun k => hC (L k) (hcov k) (hmin k)
  choose β hli hβL hβC using hex
  set K : Set (Fin n → E n) := Set.pi Set.univ fun _ => Metric.closedBall (0 : E n) C with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 C
  have hβK : ∀ k, β k ∈ K := fun k i _ => by
    simpa [mem_closedBall_zero_iff] using hβC k i
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x ∈ K, |detE x| ≤ D := by
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn continuous_detE.continuousOn
    exact ⟨D, fun x hx => by simpa using hD x hx⟩
  set M0 : ℕ := (⌈D⌉₊).factorial with hM0
  have hM0ne : M0 ≠ 0 := Nat.factorial_ne_zero _
  have : NeZero M0 := ⟨hM0ne⟩
  have hcoords := fun k => coords_denominator D (L k) (hcov k) (hli k) (hβL k) (hD _ (hβK k))
  -- every lattice vector is `evHom z` with `z` in the coordinate lattice
  have hrepr : ∀ k, ∀ x ∈ L k, ∃ z ∈ Zlat M0 (β k) (L k), x = evHom M0 (β k) z := by
    intro k x hx
    obtain ⟨z, hz⟩ := hcoords k x hx
    have hM' : (M0 : ℝ) ≠ 0 := by exact_mod_cast hM0ne
    have : x = evHom M0 (β k) z := by
      rw [evHom_apply]
      have h1 : (((⌈D⌉₊).factorial : ℤ) • x) = (M0 : ℝ) • x := by
        rw [← Int.cast_smul_eq_zsmul ℝ]; simp [hM0]
      have h2 : ∑ i, z i • β k i = ∑ i, (z i : ℝ) • β k i :=
        Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
      rw [← h2, ← hz, h1, smul_smul, inv_mul_cancel₀ hM', one_smul]
    exact ⟨z, by rw [mem_Zlat, ← this]; exact hx, this⟩
  -- finitely many coordinate lattices
  have : Finite (AddSubgroup (Fin n → ZMod M0)) :=
    Finite.of_injective (fun H : AddSubgroup (Fin n → ZMod M0) => (H : Set (Fin n → ZMod M0)))
      SetLike.coe_injective
  obtain ⟨ψ, hψ, ⟨y, hy⟩, ⟨β', -, hlim⟩⟩ :=
    exists_subseq hK β hβK (fun k => (Zlat M0 (β k) (L k)).map (redHom M0))
  have hZψ : ∀ m, Zlat M0 (β (ψ m)) (L (ψ m)) = Zlat M0 (β (ψ 0)) (L (ψ 0)) := by
    intro m
    rw [Zlat_eq_comap hM0ne (hβL (ψ m)), Zlat_eq_comap hM0ne (hβL (ψ 0))]
    have h1 := hy m
    have h2 := hy 0
    rw [h1, h2]
  set Z0 := Zlat M0 (β (ψ 0)) (L (ψ 0)) with hZ0
  -- a `ℤ`-basis of `L (ψ 0)` indexed by `Fin n`
  set L0 := L (ψ 0) with hL0
  let bz := Module.Free.chooseBasis ℤ L0
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L0) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L0, finrank_euclideanSpace_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let g : Fin n → E n := fun j => (bz (e.symm j) : E n)
  have hgL : ∀ j, g j ∈ L0 := fun j => (bz (e.symm j)).2
  have hgspan : ∀ x ∈ L0, x ∈ Submodule.span ℤ (Set.range g) := by
    intro x hx
    have h1 := bz.ofZLatticeBasis_span ℝ
    have h2 : Set.range (bz.ofZLatticeBasis ℝ L0) = Set.range g := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, by simp [g, Module.Basis.ofZLatticeBasis_apply]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by simp [g, Module.Basis.ofZLatticeBasis_apply]⟩
    rw [← h2, h1]; exact hx
  have hzz : ∀ j, ∃ z ∈ Z0, g j = evHom M0 (β (ψ 0)) z := by
    intro j
    exact hrepr (ψ 0) _ (hgL j)
  choose zz hzzZ hgz using hzz
  refine ⟨ψ, fun m j => evHom M0 (β (ψ m)) (zz j), fun j => evHom M0 β' (zz j), hψ, ?_, ?_⟩
  · intro m
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have : zz j ∈ Zlat M0 (β (ψ m)) (L (ψ m)) := by rw [hZψ m]; exact hzzZ j
      exact this
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := hrepr (ψ m) x hx
      rw [hZψ m] at hz
      have hz' : evHom M0 (β (ψ 0)) z ∈ L0 := hz
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hgspan _ hz')
      have h1 : evHom M0 (β (ψ 0)) (∑ j, c j • zz j) = evHom M0 (β (ψ 0)) z := by
        rw [map_sum, ← hc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, hgz j]
      have h2 := evHom_injective hM0ne (hli (ψ 0)) h1
      rw [← h2, map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [evHom_apply]
    refine Tendsto.const_smul (tendsto_finsetSum _ fun i _ => ?_) _
    exact (tendsto_pi_nhds.mp hlim i).const_smul _


/-- **Mahler-type selection** (the special case needed for attainment). -/
theorem selection (n : ℕ) : Selection n := by
  intro lam hlam H
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨L, hD, hZ, hc, -⟩ := H 1 one_pos
    refine ⟨L, hD, hZ, hc, fun v _ hv0 => absurd ?_ hv0⟩
    exact Subsingleton.elim v 0
  · set ε : ℕ → ℝ := fun k => lam / ((k : ℝ) + 2) with hε
    have hεpos : ∀ k, 0 < ε k := fun k => by positivity
    have hεle : ∀ k, ε k ≤ lam / 2 := fun k => by
      rw [hε]
      apply div_le_div_of_nonneg_left hlam.le (by norm_num)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    choose L hD hZ hcov hmin using fun k => H (ε k) (hεpos k)
    have hmin' : ∀ k, ∀ v ∈ L k, v ≠ 0 → lam / 2 ≤ ‖v‖ := fun k v hv hv0 =>
      le_trans (by linarith [hεle k]) (hmin k v hv hv0)
    obtain ⟨ψ, ℓ, ℓ', hψ, hspan, hlim⟩ := bounded_generators hn (half_pos hlam) L hcov hmin'
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have : Tendsto (fun k : ℕ => lam / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        apply Tendsto.div_atTop tendsto_const_nhds
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact this
    have hε' : Tendsto (fun m => ε (ψ m)) atTop (𝓝 0) := hε0.comp hψ.tendsto_atTop
    have hdet : ∀ m, |detE (ℓ m)| = 1 := by
      intro m
      have hspanR : Submodule.span ℝ (Set.range (ℓ m)) = ⊤ := by
        rw [← Submodule.span_span_of_tower ℤ ℝ, hspan m]
        exact IsZLattice.span_top
      have hli : LinearIndependent ℝ (ℓ m) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hspanR.ge (by simp)
      have := covolume_span (basisOf hli)
      rw [coe_basisOf hli, hspan m, hcov] at this
      exact this.symm
    refine limit_lattice hlim hε' hdet fun m c hc => ?_
    have hmem : ∑ j, c j • ℓ m j ∈ L (ψ m) := by
      rw [← hspan m]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hmin (ψ m) _ hmem hc

end TuriMath.MinkowskiHlawka.Lemmas
