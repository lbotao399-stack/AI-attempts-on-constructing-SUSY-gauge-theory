import TargetWardSubspace.Common

/-!
# Row 21 (`flux.flux`, `variation.spin`): finite-cutoff box-flux & stress-moment transfer

Reduces the two exact continuum box-flux clauses of `TargetReconstruction`:
* `UpperFluxLaws.flux` (exact type of `LimitData.flux.flux`), and
* `LowerVariation.spin` (exact type of `LimitData.variation.spin`),
to finite-cutoff / finite-period box-flux and angular-momentum stress-moment approximations
whose boundary/breaking error vanishes uniformly as `r → 0⁺` (along large `m`, then large `n`).

Includes:
1. `stressOf_eq_sesquilinear`: exact decomposition of `stressOf o j δ z y μ ν` into its
   `ℂ`-linear (`δ* J`) and conjugate-linear (`δ J*`) parts in `(z, y)`.
2. `box_face_injective`: every point on the 8 faces of a sufficiently small box around `x i`
   is strictly distinct from all points `x j`.
3. `boxFlux_face_limit_of_dom` and `spinFlux_face_limit_of_dom`: Dominated Convergence
   transfer from pointwise face convergence + uniform face bound (supporting `zz m n → zz m → z`,
   `yy m n → yy m → y`) to `boxFlux` / `fluxOut` of `pointsOf W`!
4. `flux_of_finite`: uniform small-box double-limit transfer → exact `UpperFluxLaws.flux`.
5. `flux_of_finite_lattice_ward`: connects `Paper.SmearedWard.localWard` directly to
   `UpperFluxLaws.flux` via `discrete_gauss_localWard`!
6. `spin_of_finite`: uniform small-box double-limit transfer → exact `LowerVariation.spin`.

**What remains open:** the finite-cutoff box-flux / contact / breaking estimates and the
face-point convergence + uniform dominated bounds themselves beside separated words.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Helpers: sesquilinear decomposition of `stressOf` and face injectivity -/

/-- The `δ* J` part of `variationTensor`, which is `ℂ`-linear in `(z, y)`. -/
def varHolPart (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (weight μ / (8 * weight ν)) • ∑ α, ∑ β, sigma ν β α •
    o.adjointVariation (δ β) (currentOf j z y μ α)

/-- The `δ J*` part of `variationTensor`, which is conjugate-linear in `(z, y)`. -/
def varConjPart (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (weight μ / (8 * weight ν)) • ∑ α, ∑ β, sigma ν β α •
    δ α (o.star (currentOf j z y μ β))

/-- The symmetric `δ* J` part of `stressOf`. -/
def stressHol (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (1/2 : ℂ) • (varHolPart o j δ z y μ ν + varHolPart o j δ z y ν μ)

/-- The symmetric `δ J*` part of `stressOf`. -/
def stressConj (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (1/2 : ℂ) • (varConjPart o j δ z y μ ν + varConjPart o j δ z y ν μ)

/-- Exact decomposition of `stressOf o j δ z y μ ν` into its `ℂ`-linear `(z, y)` terms
and conjugate-linear `(conj z, conj y)` terms (reflecting `Ops.star : V →ₛₗ[starRingEnd ℂ] V`). -/
theorem stressOf_eq_sesquilinear (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) :
    stressOf o j δ z y μ ν =
      z • stressHol o j δ 1 0 μ ν + y • stressHol o j δ 0 1 μ ν +
      (starRingEnd ℂ z) • stressConj o j δ 1 0 μ ν +
      (starRingEnd ℂ y) • stressConj o j δ 0 1 μ ν := by
  have hcur (ρ : Fin 4) (α : Fin 2) :
      currentOf j z y ρ α = z • currentOf j 1 0 ρ α + y • currentOf j 0 1 ρ α := by
    unfold currentOf TargetReconstruction.current
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    funext m
    change (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
        (z * (diracGamma a * diracGamma b * diracGamma ρ) (Fin.castAdd 2 α) s +
         y * (diracGamma ρ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
          unit (.strength a b s) m) =
      z * (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
        (1 * (diracGamma a * diracGamma b * diracGamma ρ) (Fin.castAdd 2 α) s +
         0 * (diracGamma ρ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
          unit (.strength a b s) m) +
      y * (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
        (0 * (diracGamma a * diracGamma b * diracGamma ρ) (Fin.castAdd 2 α) s +
         1 * (diracGamma ρ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
          unit (.strength a b s) m)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hvar (a b : Fin 4) :
      variationTensor o j δ z y a b =
        z • varHolPart o j δ 1 0 a b + y • varHolPart o j δ 0 1 a b +
        (starRingEnd ℂ z) • varConjPart o j δ 1 0 a b +
        (starRingEnd ℂ y) • varConjPart o j δ 0 1 a b := by
    unfold variationTensor varHolPart varConjPart
    rw [smul_comm z, smul_comm y, smul_comm (starRingEnd ℂ z), smul_comm (starRingEnd ℂ y),
      ← smul_add, ← smul_add, ← smul_add]
    congr 1
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hcur a α, hcur a β, map_add, map_smul, map_smul,
      map_add, map_smulₛₗ, map_smulₛₗ, map_add, map_smul, map_smul]
    module
  unfold stressOf stressHol stressConj
  rw [hvar μ ν, hvar ν μ]
  module

/-- For any injective configuration `x`, there is a positive radius `r₀` such that for every
`0 < r < r₀`, every face point `x i + ι(μ, ±r, p)` with `p ∈ Icc (-r) r` is distinct from all
points `x j` (so `Fin.cons facePt x` is injective). -/
theorem exists_box_radius {k : ℕ} {x : Fin k → Space} (hx : Function.Injective x) (i : Fin k) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∀ (μ : Fin 4) (s : ℝ), s = r ∨ s = -r →
      ∀ p ∈ Set.Icc (fun _ : Fin 3 => -r) (fun _ => r),
        Function.Injective (Fin.cons (x i + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)) x) := by
  have hsep : ∃ δ > 0, ∀ j : Fin k, j ≠ i → δ ≤ ‖x j - x i‖ := by
    let S : Finset (Fin k) := Finset.univ.erase i
    by_cases hne : S.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j => ‖x j - x i‖) hne
      have hpos : 0 < ‖x j₀ - x i‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        exact fun heq => (Finset.mem_erase.mp hj₀).1 (hx heq)
      exact ⟨‖x j₀ - x i‖, hpos, fun j hj => hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
    · refine ⟨1, one_pos, fun j hj => ?_⟩
      exact absurd ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ hne
  obtain ⟨δ, hδ, hdist⟩ := hsep
  refine ⟨δ / 3, by linarith, fun r hr μ s hs p hp => ?_⟩
  let q : Space := x i + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)
  have hq_ne : ∀ j : Fin k, q ≠ x j := by
    intro j heq
    by_cases hji : j = i
    · subst hji
      have hcoord : q μ - x j μ = s := by simp [q]
      have h0 : q μ - x j μ = 0 := by rw [heq, sub_self]
      rcases hs with rfl | rfl <;> linarith [hr.1]
    · have hle_coord : ∀ ν : Fin 4, |(q - x i) ν| ≤ r := by
        intro ν
        by_cases hν : ν = μ
        · subst hν
          have : (q - x i) ν = s := by simp [q]
          rw [this]; rcases hs with rfl | rfl <;> simp [abs_of_pos hr.1]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hν
          have : (q - x i) (μ.succAbove a) = p a := by simp [q]
          rw [this, abs_le]
          exact ⟨hp.1 a, hp.2 a⟩
      have hnorm_le : ‖q - x i‖ ≤ 2 * r := by
        have hsq : ‖q - x i‖ ^ 2 ≤ (2 * r) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have : ∑ ν : Fin 4, ‖(q - x i) ν‖ ^ 2 ≤ ∑ _ : Fin 4, r ^ 2 :=
            Finset.sum_le_sum fun ν _ => by
              rw [Real.norm_eq_abs]
              nlinarith [hle_coord ν, abs_nonneg ((q - x i) ν)]
          refine this.trans_eq ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        nlinarith [norm_nonneg (q - x i), hr.1]
      have := hdist j hji
      rw [← heq] at this
      linarith [hr.2]
  exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨j, hj⟩; exact hq_ne j hj.symm, hx⟩

/-! ## Dominated convergence on box faces -/

/-- Dominated convergence for `boxFlux` on a fixed box `r` from pointwise convergence on
the 8 compact faces `Icc (-r) r` and a uniform bound `B`. -/
theorem boxFlux_tendsto_of_dom {k : ℕ} {Gseq : ℕ → Points V} {G : Points V}
    {J : Fin 4 → V} {c : Space} {r : ℝ} {x : Fin k → Space} {u : Fin k → V} {B : ℝ}
    (hmeas : ∀ n μ (s : ℝ), s = r ∨ s = -r →
      AEStronglyMeasurable (fun p : Fin 3 → ℝ =>
        Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)) x)
          (Fin.cons (J μ) u))
        (volume.restrict (Set.Icc (fun _ : Fin 3 => -r) (fun _ => r))))
    (hbd : ∀ᶠ n in atTop, ∀ μ (s : ℝ), s = r ∨ s = -r →
      ∀ p ∈ Set.Icc (fun _ : Fin 3 => -r) (fun _ => r),
        ‖Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)) x)
          (Fin.cons (J μ) u)‖ ≤ B)
    (hpt : ∀ μ (s : ℝ), s = r ∨ s = -r →
      ∀ p ∈ Set.Icc (fun _ : Fin 3 => -r) (fun _ => r),
        Tendsto (fun n => Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)) x)
          (Fin.cons (J μ) u)) atTop
          (𝓝 (G (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)) x)
            (Fin.cons (J μ) u)))) :
    Tendsto (fun n => boxFlux (Gseq n) J c r x u) atTop (𝓝 (boxFlux G J c r x u)) := by
  let S := Set.Icc (fun _ : Fin 3 => -r) (fun _ => r)
  have hS_fin : volume S < ⊤ := (isCompact_Icc.measure_lt_top)
  have hbound_int : Integrable (fun _ : Fin 3 → ℝ => 2 * B) (volume.restrict S) :=
    integrableOn_const (hs := hS_fin.ne)
  refine tendsto_finsetSum Finset.univ fun μ _ => ?_
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * B) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun n => (hmeas n μ r (Or.inl rfl)).sub (hmeas n μ (-r) (Or.inr rfl))
  · filter_upwards [hbd] with n hn
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
    calc ‖Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth r p : Fin 4 → ℝ)) x) (Fin.cons (J μ) u) -
            Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth (-r) p : Fin 4 → ℝ)) x) (Fin.cons (J μ) u)‖
        ≤ ‖Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth r p : Fin 4 → ℝ)) x) (Fin.cons (J μ) u)‖ +
          ‖Gseq n (k + 1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth (-r) p : Fin 4 → ℝ)) x) (Fin.cons (J μ) u)‖ :=
            norm_sub_le _ _
      _ ≤ B + B := add_le_add (hn μ r (Or.inl rfl) p hp) (hn μ (-r) (Or.inr rfl) p hp)
      _ = 2 * B := by ring
  · filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
    exact (hpt μ r (Or.inl rfl) p hp).sub (hpt μ (-r) (Or.inr rfl) p hp)

/-- Dominated convergence for `fluxOut` of the angular-momentum stress moment on a fixed box `r`. -/
theorem spinFlux_tendsto_of_dom {k : ℕ} {Gseq : ℕ → Points V} {G : Points V}
    {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V}
    {z y : ℂ} {ρ σ : Fin 4} {c : Space} {r : ℝ}
    {x : Fin (k + 1) → Space} {u : Fin (k + 1) → V} {B : ℝ}
    (hmeas : ∀ n μ (s : ℝ), s = r ∨ s = -r →
      AEStronglyMeasurable (fun p : Fin 3 → ℝ =>
        let q := c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)
        ((q - c) ρ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
          ((q - c) σ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u))
        (volume.restrict (Set.Icc (fun _ : Fin 3 => -r) (fun _ => r))))
    (hbd : ∀ᶠ n in atTop, ∀ μ (s : ℝ), s = r ∨ s = -r →
      ∀ p ∈ Set.Icc (fun _ : Fin 3 => -r) (fun _ => r),
        let q := c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)
        ‖((q - c) ρ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
          ((q - c) σ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u)‖ ≤ B)
    (hpt : ∀ μ (s : ℝ), s = r ∨ s = -r →
      ∀ p ∈ Set.Icc (fun _ : Fin 3 => -r) (fun _ => r),
        let q := c + WithLp.toLp 2 (μ.insertNth s p : Fin 4 → ℝ)
        Tendsto (fun n =>
          ((q - c) ρ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
            ((q - c) σ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u))
          atTop
          (𝓝 (((q - c) ρ : ℂ) * G (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
            ((q - c) σ : ℂ) * G (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u)))) :
    Tendsto (fun n => fluxOut (fun μ q =>
        ((q - c) ρ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
          ((q - c) σ : ℂ) * Gseq n (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u)) c r)
      atTop
      (𝓝 (fluxOut (fun μ q =>
        ((q - c) ρ : ℂ) * G (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ σ) u) -
          ((q - c) σ : ℂ) * G (k + 2) (Fin.cons q x) (Fin.cons (stressOf o j δ z y μ ρ) u)) c r)) := by
  let S := Set.Icc (fun _ : Fin 3 => -r) (fun _ => r)
  have hS_fin : volume S < ⊤ := isCompact_Icc.measure_lt_top
  have hbound_int : Integrable (fun _ : Fin 3 → ℝ => 2 * B) (volume.restrict S) :=
    integrableOn_const (hs := hS_fin.ne)
  refine tendsto_finsetSum Finset.univ fun μ _ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * B) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun n => (hmeas n μ r (Or.inl rfl)).sub (hmeas n μ (-r) (Or.inr rfl))
  · filter_upwards [hbd] with n hn
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
    calc _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hn μ r (Or.inl rfl) p hp) (hn μ (-r) (Or.inr rfl) p hp)
      _ = 2 * B := by ring
  · filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
    exact (hpt μ r (Or.inl rfl) p hp).sub (hpt μ (-r) (Or.inr rfl) p hp)

/-! ## Row 21 (a): `UpperFluxLaws.flux` from finite-cutoff box-flux identities -/

/-- **Row 21 (a) (`LimitData.flux.flux`):**
transfers finite-cutoff / finite-period box-flux approximations `Fmn` (with target
approximations `tmn` and uniform small-`r` vanishing boundary/breaking error) directly
into the exact `UpperFluxLaws.flux` field of `TargetReconstruction.LimitData`. -/
theorem flux_of_finite
    (o : Ops V) (W : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (hdata : ∀ α k (u : Fin k → V) (x : Fin k → Space), Function.Injective x → ∀ i : Fin k,
      ∃ (r₀ : ℝ) (Fmn : ℕ → ℕ → ℝ → ℂ) (tmn : ℕ → ℕ → ℂ),
        0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => Fmn m n r) atTop (𝓝 (Fm m))) ∧
          Tendsto Fm atTop
            (𝓝 (boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u))) ∧
        (∃ tm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => tmn m n) atTop (𝓝 (tm m))) ∧
          Tendsto tm atTop
            (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖Fmn m n r - tmn m n‖ ≤ η)) :
    ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
      Tendsto (fun r => boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u)
        (𝓝[>] 0)
        (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n)) := by
  intro α k u x hx i
  obtain ⟨r₀, Fmn, tmn, _, hF, ht, hdef⟩ := hdata α k u x hx i
  exact flux_double_limit_zero hF ht hdef

/-- Dependent-lattice version connecting `Paper.SmearedWard.localWard` via `discrete_gauss_localWard`
directly to `UpperFluxLaws.flux`. -/
theorem flux_of_discrete_gauss_ward
    (o : Ops V) (W : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (hdata : ∀ α k (u : Fin k → V) (x : Fin k → Space), Function.Injective x → ∀ i : Fin k,
      ∃ (r₀ : ℝ)
        (O : ∀ m n, GaugeField (N m n * 2) → Grassmann (N m n))
        (a b zz yy : ℕ → ℕ → ℝ → ℂ)
        (scale : ℕ → ℕ → ℝ → ℂ)
        (x₀ : ∀ m n, ℝ → Lattice (N m n))
        (L : ℕ → ℕ → ℝ → Fin 4 → ℕ)
        (tmn : ℕ → ℕ → ℂ),
        0 < r₀ ∧
        (∀ m n, Smooth (O m n)) ∧
        (∀ m n r μ, 0 < L m n r μ) ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => scale m n r *
            ∑ μ : Fin 4, ∑ p ∈ faceIdx (L m n r) μ,
              (expectation (β m n) c (fun U => O m n U *
                  SmearedWard.mixed (zz m n r) (yy m n r) (faceHi (x₀ m n r) (L m n r) μ p) μ (Fin.castAdd 2 α) U) -
               expectation (β m n) c (fun U => O m n U *
                  SmearedWard.mixed (zz m n r) (yy m n r) (faceLo (x₀ m n r) μ p) μ (Fin.castAdd 2 α) U)))
            atTop (𝓝 (Fm m))) ∧
          Tendsto Fm atTop
            (𝓝 (boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u))) ∧
        (∃ tm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => tmn m n) atTop (𝓝 (tm m))) ∧
          Tendsto tm atTop
            (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ n in atTop,
            ‖scale m n r * (∑ s ∈ boxIdx (L m n r),
                SmearedWard.contact (β m n) c (a m n r) (b m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) (O m n)) -
              tmn m n‖ ≤ η / 2) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ n in atTop,
            ‖scale m n r * (∑ s ∈ boxIdx (L m n r),
                expectation (β m n) c (fun U => O m n U *
                  SmearedWard.remainder (β m n) (wilsonFamily (N m n) (β m n) hc)
                    (a m n r) (b m n r) (zz m n r) (yy m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) U))‖ ≤ η / 2)) :
    ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
      Tendsto (fun r => boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u)
        (𝓝[>] 0)
        (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n)) := by
  refine flux_of_finite o W j δ z y fun α k u x hx i => ?_
  obtain ⟨r₀, O, a, b, zz, yy, scale, x₀, L, tmn, hr₀, hOs, hLp, hF, ht, hcon, hrem⟩ :=
    hdata α k u x hx i
  refine ⟨r₀, fun m n r => scale m n r *
      ∑ μ : Fin 4, ∑ p ∈ faceIdx (L m n r) μ,
        (expectation (β m n) c (fun U => O m n U *
            SmearedWard.mixed (zz m n r) (yy m n r) (faceHi (x₀ m n r) (L m n r) μ p) μ (Fin.castAdd 2 α) U) -
         expectation (β m n) c (fun U => O m n U *
            SmearedWard.mixed (zz m n r) (yy m n r) (faceLo (x₀ m n r) μ p) μ (Fin.castAdd 2 α) U)),
    tmn, hr₀, hF, ht, fun η hη => ?_⟩
  obtain ⟨r₁, hr₁, hc₁⟩ := hcon η hη
  obtain ⟨r₂, hr₂, hr₂'⟩ := hrem η hη
  refine ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans_lt hr₁.2⟩, fun r hr => ?_⟩
  have h1 := hc₁ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have h2 := hr₂' r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  filter_upwards [h1, h2] with m hm1 hm2
  filter_upwards [hm1, hm2] with n hn1 hn2
  rw [discrete_gauss_localWard (β m n) hc (a m n r) (b m n r) (zz m n r) (yy m n r)
    (Fin.castAdd 2 α) (hOs m n) (x₀ m n r) (L m n r) (hLp m n r)]
  rw [Finset.sum_sub_distrib, mul_sub]
  calc ‖(scale m n r * ∑ s ∈ boxIdx (L m n r),
            SmearedWard.contact (β m n) c (a m n r) (b m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) (O m n) -
          scale m n r * ∑ s ∈ boxIdx (L m n r),
            expectation (β m n) c (fun U => O m n U *
              SmearedWard.remainder (β m n) (wilsonFamily (N m n) (β m n) hc)
                (a m n r) (b m n r) (zz m n r) (yy m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) U)) -
          tmn m n‖
      = ‖(scale m n r * ∑ s ∈ boxIdx (L m n r),
            SmearedWard.contact (β m n) c (a m n r) (b m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) (O m n) -
          tmn m n) -
        scale m n r * ∑ s ∈ boxIdx (L m n r),
            expectation (β m n) c (fun U => O m n U *
              SmearedWard.remainder (β m n) (wilsonFamily (N m n) (β m n) hc)
                (a m n r) (b m n r) (zz m n r) (yy m n r) (boxSite (x₀ m n r) s) (Fin.castAdd 2 α) U)‖ := by
        ring_nf
    _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn1 hn2
    _ = η := by ring

/-! ## Row 21 (b): `LowerVariation.spin` from finite-cutoff stress-moment identities -/

/-- **Row 21 (b) (`LimitData.variation.spin`):**
transfers finite-cutoff / finite-period angular-momentum stress-moment flux approximations
`Fmn` (with target approximations `tmn` and uniform small-`r` vanishing boundary/breaking error)
directly into the exact `LowerVariation.spin` field of `TargetReconstruction.LimitData`. -/
theorem spin_of_finite
    (o : Ops V) (W : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (n : Fin 4 → Fin 4 → V → ℂ)
    (hdata : ∀ ρ σ k (i : Fin (k + 1)) (u : Fin (k + 1) → V) (x : Fin (k + 1) → Space),
      Function.Injective x →
      ∃ (r₀ : ℝ) (Fmn : ℕ → ℕ → ℝ → ℂ) (tmn : ℕ → ℕ → ℂ),
        0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun l => Fmn m l r) atTop (𝓝 (Fm m))) ∧
          Tendsto Fm atTop
            (𝓝 (fluxOut (fun μ p =>
              ((p - x i) ρ : ℂ) * pointsOf W (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
                ((p - x i) σ : ℂ) * pointsOf W (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
              (x i) r))) ∧
        (∃ tm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun l => tmn m l) atTop (𝓝 (tm m))) ∧
          Tendsto tm atTop
            (𝓝 (pointsOf W (k + 1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
              n ρ σ (u i) * pointsOf W k (fun a => x (i.succAbove a)) fun a => u (i.succAbove a)))) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ l in atTop, ‖Fmn m l r - tmn m l‖ ≤ η)) :
    ∀ ρ σ k (i : Fin (k + 1)) (u : Fin (k + 1) → V) x, Function.Injective x →
      Tendsto (fun r => fluxOut (fun μ p =>
        ((p - x i) ρ : ℂ) * pointsOf W (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
          ((p - x i) σ : ℂ) * pointsOf W (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
        (x i) r) (𝓝[>] 0)
        (𝓝 (pointsOf W (k + 1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
          n ρ σ (u i) * pointsOf W k (fun a => x (i.succAbove a)) fun a => u (i.succAbove a))) := by
  intro ρ σ k i u x hx
  obtain ⟨r₀, Fmn, tmn, _, hF, ht, hdef⟩ := hdata ρ σ k i u x hx
  exact flux_double_limit_zero hF ht hdef

end
end TargetWardSubspace
