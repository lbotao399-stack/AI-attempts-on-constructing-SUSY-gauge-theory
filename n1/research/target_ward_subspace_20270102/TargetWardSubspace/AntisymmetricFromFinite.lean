import TargetWardSubspace.Common

/-!
# Row 20 (`variation.antisymmetric`): finite-cutoff stress-curl/antisymmetry transfer

Reduces `TargetReconstruction.LowerVariation.antisymmetric` (exact type of
`LimitData.variation.antisymmetric`):
```lean
∀ μ ν, NullOn W M (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ -
  ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))
```
to finite-cutoff stress-curl / antisymmetry identities with explicit vanishing defect
**strictly beside words of `M`**, supporting both:
* coefficient convergence `zz m n → zz m → z`, `yy m n → yy m → y` (via the exact
  sesquilinear decomposition `variationTensor_eq_sesquilinear`, accounting for the
  conjugate-linearity of `Ops.star`);
* direct label form (`antisymmetricOnM_of_finite_direct`);
* lattice forward-difference-quotient form replacing `(d ρ (R σ), f)` by
  `-(R σ, quotientTest f (p m / N m n) ρ)` via `differenceLimit` and `WardPeriods.parts_word`
  (`antisymmetricOnM_of_finite_difference`).

**What remains open:** the finite-cutoff antisymmetry/curl breaking estimate itself beside
words of `M`.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Sesquilinear decomposition of `variationTensor` in `(z, y)` -/

theorem currentOf_eq_linear (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (μ : Fin 4) (α : Fin 2) :
    currentOf j z y μ α = z • currentOf j 1 0 μ α + y • currentOf j 0 1 μ α := by
  unfold currentOf TargetReconstruction.current
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  funext m
  change (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
      (z * (diracGamma a * diracGamma b * diracGamma μ) (Fin.castAdd 2 α) s +
       y * (diracGamma μ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
        unit (.strength a b s) m) =
    z * (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
      (1 * (diracGamma a * diracGamma b * diracGamma μ) (Fin.castAdd 2 α) s +
       0 * (diracGamma μ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
        unit (.strength a b s) m) +
    y * (∑ a : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
      (0 * (diracGamma a * diracGamma b * diracGamma μ) (Fin.castAdd 2 α) s +
       1 * (diracGamma μ * diracGamma a * diracGamma b) (Fin.castAdd 2 α) s) *
        unit (.strength a b s) m)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The `δ* J` part of `variationTensor`, which is `ℂ`-linear in `(z, y)`. -/
def antisymmHolTerm (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (weight μ / (8 * weight ν)) • ∑ α, ∑ β, sigma ν β α •
    o.adjointVariation (δ β) (currentOf j z y μ α)

/-- The `δ J*` part of `variationTensor`, which is conjugate-linear in `(z, y)`. -/
def antisymmConjTerm (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (weight μ / (8 * weight ν)) • ∑ α, ∑ β, sigma ν β α •
    δ α (o.star (currentOf j z y μ β))

/-- Exact decomposition of `variationTensor` into its `ℂ`-linear (`δ* J`) and
conjugate-linear (`δ J*`) parts in `(z, y)`. -/
theorem variationTensor_eq_sesquilinear (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) :
    variationTensor o j δ z y μ ν =
      z • antisymmHolTerm o j δ 1 0 μ ν + y • antisymmHolTerm o j δ 0 1 μ ν +
      (starRingEnd ℂ z) • antisymmConjTerm o j δ 1 0 μ ν +
      (starRingEnd ℂ y) • antisymmConjTerm o j δ 0 1 μ ν := by
  unfold variationTensor antisymmHolTerm antisymmConjTerm
  rw [smul_comm z, smul_comm y, smul_comm (starRingEnd ℂ z), smul_comm (starRingEnd ℂ y),
    ← smul_add, ← smul_add, ← smul_add]
  congr 1
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [currentOf_eq_linear j z y μ α, currentOf_eq_linear j z y μ β,
    map_add, map_smul, map_smul,
    map_add, map_smulₛₗ, map_smulₛₗ, map_add, map_smul, map_smul]
  module

/-- The antisymmetry-minus-curl label appearing in `LowerVariation.antisymmetric`. -/
def antisymmDefectLabel (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (R : Fin 4 → V) (μ ν : Fin 4) : V :=
  variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ -
    ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ)

/-- The bare antisymmetric difference of `variationTensor`. -/
def antisymmPart (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (z y : ℂ) (μ ν : Fin 4) : V :=
  variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ

/-- Antisymmetric combination of the `δ* J` (`ℂ`-linear) term. -/
def antisymmHol (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (z y : ℂ) (μ ν : Fin 4) : V :=
  antisymmHolTerm o j δ z y μ ν - antisymmHolTerm o j δ z y ν μ

/-- Antisymmetric combination of the `δ J*` (conjugate-linear) term. -/
def antisymmConj (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (z y : ℂ) (μ ν : Fin 4) : V :=
  antisymmConjTerm o j δ z y μ ν - antisymmConjTerm o j δ z y ν μ

theorem antisymmPart_eq_sesquilinear (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) :
    antisymmPart o j δ z y μ ν =
      z • antisymmHol o j δ 1 0 μ ν + y • antisymmHol o j δ 0 1 μ ν +
      (starRingEnd ℂ z) • antisymmConj o j δ 1 0 μ ν +
      (starRingEnd ℂ y) • antisymmConj o j δ 0 1 μ ν := by
  unfold antisymmPart antisymmHol antisymmConj
  rw [variationTensor_eq_sesquilinear o j δ z y μ ν,
    variationTensor_eq_sesquilinear o j δ z y ν μ]
  module

private lemma linear_label_five {o : Ops V} {p : ℕ → ℝ} {S : ℕ → Word V → ℂ}
    (hp : PeriodicLaws o p S) (m : ℕ) (u u' : Word V) (f : Test)
    (hsep0 : Separate (p m) (u ++ (0, f) :: u'))
    (a1 a2 a3 a4 : ℂ) (X1 X2 X3 X4 C0 : V) :
    S m (u ++ (a1 • X1 + a2 • X2 + a3 • X3 + a4 • X4 - C0, f) :: u') =
      a1 * S m (u ++ (X1, f) :: u') + a2 * S m (u ++ (X2, f) :: u') +
      a3 * S m (u ++ (X3, f) :: u') + a4 * S m (u ++ (X4, f) :: u') -
      S m (u ++ (C0, f) :: u') := by
  have sep : ∀ v : V, Separate (p m) (u ++ (v, f) :: u') := fun _ => separate_update_label hsep0
  have hz0 : S m (u ++ (0, f) :: u') = 0 := by
    have := hp.linear_label m u u' 1 0 0 f (sep 0)
    rw [one_smul, zero_add, one_mul] at this
    linear_combination -this
  have h1 := hp.linear_label m u u' (-1) C0 (a1 • X1 + a2 • X2 + a3 • X3 + a4 • X4) f (sep C0)
  have h2 := hp.linear_label m u u' a1 X1 (a2 • X2 + a3 • X3 + a4 • X4) f (sep X1)
  have h3 := hp.linear_label m u u' a2 X2 (a3 • X3 + a4 • X4) f (sep X2)
  have h4 := hp.linear_label m u u' a3 X3 (a4 • X4) f (sep X3)
  have h5 := hp.linear_label m u u' a4 X4 0 f (sep X4)
  rw [show a1 • X1 + a2 • X2 + a3 • X3 + a4 • X4 - C0 =
        (-1 : ℂ) • C0 + (a1 • X1 + a2 • X2 + a3 • X3 + a4 • X4) by module, h1,
      show a1 • X1 + a2 • X2 + a3 • X3 + a4 • X4 =
        a1 • X1 + (a2 • X2 + a3 • X3 + a4 • X4) by module, h2,
      show a2 • X2 + a3 • X3 + a4 • X4 =
        a2 • X2 + (a3 • X3 + a4 • X4) by module, h3, h4,
      show a4 • X4 = a4 • X4 + 0 by simp, h5, hz0]
  ring

/-! ## Step 1: Period-level transfer with `z_m → z`, `y_m → y` -/

/-- **Row 20 (periods → `LowerVariation.antisymmetric`):** allows period-dependent
coefficients `zz m → z`, `yy m → y` and vanishing defect beside words of `M`. -/
theorem antisymmetricOnM_of_periods
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (R : Fin 4 → V)
    (p : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ) (M : Submodule ℂ V)
    (zz yy : ℕ → ℂ) (z y : ℂ)
    (hp : PeriodicLaws o p S)
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hzz : Tendsto zz atTop (𝓝 z)) (hyy : Tendsto yy atTop (𝓝 y))
    (hdef : ∀ μ ν (u u' : Word V) (f : Test),
      LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
      Tendsto (fun m => S m (u ++ (antisymmDefectLabel o j d δ (zz m) (yy m) R μ ν, f) :: u'))
        atTop (𝓝 0)) :
    ∀ μ ν, NullOn W M (antisymmDefectLabel o j d δ z y R μ ν) := by
  intro μ ν u u' f hM hdisj
  have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
  let H1 := antisymmHol o j δ 1 0 μ ν
  let H2 := antisymmHol o j δ 0 1 μ ν
  let K1 := antisymmConj o j δ 1 0 μ ν
  let K2 := antisymmConj o j δ 0 1 μ ν
  let C0 := ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ)
  have hlab (a b : ℂ) :
      antisymmDefectLabel o j d δ a b R μ ν =
        a • H1 + b • H2 + (starRingEnd ℂ a) • K1 + (starRingEnd ℂ b) • K2 - C0 := by
    unfold antisymmDefectLabel
    change antisymmPart o j δ a b μ ν - C0 = _
    rw [antisymmPart_eq_sesquilinear]
  have hSlin : ∀ᶠ m in atTop,
      S m (u ++ (antisymmDefectLabel o j d δ (zz m) (yy m) R μ ν, f) :: u') =
        zz m * S m (u ++ (H1, f) :: u') + yy m * S m (u ++ (H2, f) :: u') +
        (starRingEnd ℂ (zz m)) * S m (u ++ (K1, f) :: u') +
        (starRingEnd ℂ (yy m)) * S m (u ++ (K2, f) :: u') -
        S m (u ++ (C0, f) :: u') := by
    filter_upwards [disjoined_eventually_separate hp.periods hdisj0] with m ⟨hsep0, _⟩
    rw [hlab]
    exact linear_label_five hp m u u' f hsep0 (zz m) (yy m)
      (starRingEnd ℂ (zz m)) (starRingEnd ℂ (yy m)) H1 H2 K1 K2 C0
  have hWlin : W (u ++ (antisymmDefectLabel o j d δ z y R μ ν, f) :: u') =
      z * W (u ++ (H1, f) :: u') + y * W (u ++ (H2, f) :: u') +
      (starRingEnd ℂ z) * W (u ++ (K1, f) :: u') +
      (starRingEnd ℂ y) * W (u ++ (K2, f) :: u') -
      W (u ++ (C0, f) :: u') := by
    have hSeq : ∀ᶠ m in atTop,
        S m (u ++ (antisymmDefectLabel o j d δ z y R μ ν, f) :: u') =
          z * S m (u ++ (H1, f) :: u') + y * S m (u ++ (H2, f) :: u') +
          (starRingEnd ℂ z) * S m (u ++ (K1, f) :: u') +
          (starRingEnd ℂ y) * S m (u ++ (K2, f) :: u') -
          S m (u ++ (C0, f) :: u') := by
      filter_upwards [disjoined_eventually_separate hp.periods hdisj0] with m ⟨hsep0, _⟩
      rw [hlab]
      exact linear_label_five hp m u u' f hsep0 z y
        (starRingEnd ℂ z) (starRingEnd ℂ y) H1 H2 K1 K2 C0
    have hlimT := hlim _ (disjoined_update_label (v' := antisymmDefectLabel o j d δ z y R μ ν) hdisj0)
    have hlimR := ((((hlim _ (disjoined_update_label (v' := H1) hdisj0)).const_mul z).add
        ((hlim _ (disjoined_update_label (v' := H2) hdisj0)).const_mul y)).add
        ((hlim _ (disjoined_update_label (v' := K1) hdisj0)).const_mul (starRingEnd ℂ z))).add
        ((hlim _ (disjoined_update_label (v' := K2) hdisj0)).const_mul (starRingEnd ℂ y))
        |>.sub (hlim _ (disjoined_update_label (v' := C0) hdisj0))
    exact tendsto_nhds_unique (hlimT.congr' hSeq) hlimR
  rw [hWlin]
  have hzzc : Tendsto (fun m => starRingEnd ℂ (zz m)) atTop (𝓝 (starRingEnd ℂ z)) :=
    (Complex.continuous_conj.tendsto z).comp hzz
  have hyyc : Tendsto (fun m => starRingEnd ℂ (yy m)) atTop (𝓝 (starRingEnd ℂ y)) :=
    (Complex.continuous_conj.tendsto y).comp hyy
  have hL := ((((hzz.mul (hlim _ (disjoined_update_label (v' := H1) hdisj0))).add
      (hyy.mul (hlim _ (disjoined_update_label (v' := H2) hdisj0)))).add
      (hzzc.mul (hlim _ (disjoined_update_label (v' := K1) hdisj0)))).add
      (hyyc.mul (hlim _ (disjoined_update_label (v' := K2) hdisj0)))).sub
      (hlim _ (disjoined_update_label (v' := C0) hdisj0))
  exact tendsto_nhds_unique (hL.congr' (hSlin.mono fun _ h => h.symm))
    (hdef μ ν u u' f hM hdisj0)

/-! ## Step 2: Finite-cutoff direct transfer into `LowerVariation.antisymmetric` -/

/-- **Row 20 (finite cutoffs direct → `LowerVariation.antisymmetric`):**
accepts finite-cutoff stress-curl/antisymmetry defects with cutoff-dependent coefficients
`zmn → zm → z`, `ymn → ym → y` (including conjugate terms `conj zmn`, `conj ymn`),
strictly beside words of `M`. -/
theorem antisymmetricOnM_of_finite_direct
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (R : Fin 4 → V)
    (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (t : ℕ → ℕ) (ht : StrictMono t)
    (zmn ymn : ℕ → ℕ → ℂ) (zm ym : ℕ → ℂ) (z y : ℂ)
    (hp : PeriodicLaws o p S)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hzn : ∀ᶠ i in atTop, Tendsto (fun n => zmn (t i) n) atTop (𝓝 (zm (t i))))
    (hyn : ∀ᶠ i in atTop, Tendsto (fun n => ymn (t i) n) atTop (𝓝 (ym (t i))))
    (hzm : Tendsto (fun i => zm (t i)) atTop (𝓝 z))
    (hym : Tendsto (fun i => ym (t i)) atTop (𝓝 y))
    (hdef : ∀ μ ν (u u' : Word V) (f : Test),
      LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∀ᶠ n in atTop,
          ‖zmn (t i) n * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmHol o j δ 1 0 μ ν, f) :: u') +
            ymn (t i) n * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmHol o j δ 0 1 μ ν, f) :: u') +
            (starRingEnd ℂ (zmn (t i) n)) * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmConj o j δ 1 0 μ ν, f) :: u') +
            (starRingEnd ℂ (ymn (t i) n)) * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmConj o j δ 0 1 μ ν, f) :: u') -
            (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ), f) :: u')‖ ≤ η i) :
    ∀ μ ν, NullOn W M (antisymmDefectLabel o j d δ z y R μ ν) := by
  have hp' : PeriodicLaws o (p ∘ t) (S ∘ t) :=
    { periods := hp.periods.comp ht.tendsto_atTop
      cells := let ⟨ℓ, hℓ, hev⟩ := hp.cells; ⟨ℓ, hℓ, ht.tendsto_atTop.eventually hev⟩
      empty := fun i => hp.empty (t i)
      linear_label := fun i => hp.linear_label (t i)
      linear_test := fun i => hp.linear_test (t i)
      even := fun i => hp.even (t i)
      odd := fun i => hp.odd (t i)
      seam := fun i => hp.seam (t i)
      translation := fun i => hp.translation (t i)
      rotation := fun i => hp.rotation (t i)
      positive := fun i => hp.positive (t i)
      star_star := fun i => hp.star_star (t i)
      star_rot := fun i => hp.star_rot (t i)
      many := fun A => let ⟨C, K, j', hev⟩ := hp.many A; ⟨C, K, j', ht.tendsto_atTop.eventually hev⟩ }
  refine antisymmetricOnM_of_periods o j d δ R (p ∘ t) (S ∘ t) W M (zm ∘ t) (ym ∘ t) z y
    hp' (fun w hd => (hlim w hd).comp ht.tendsto_atTop) hzm hym ?_
  intro μ ν u u' f hM hdisj0
  obtain ⟨η, hη, hb⟩ := hdef μ ν u u' f hM hdisj0
  let H1 := antisymmHol o j δ 1 0 μ ν
  let H2 := antisymmHol o j δ 0 1 μ ν
  let K1 := antisymmConj o j δ 1 0 μ ν
  let K2 := antisymmConj o j δ 0 1 μ ν
  let C0 := ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ)
  have hm_le : ∀ᶠ i in atTop,
      ‖S (t i) (u ++ (antisymmDefectLabel o j d δ (zm (t i)) (ym (t i)) R μ ν, f) :: u')‖ ≤ η i := by
    filter_upwards [disjoined_eventually_separate hp'.periods hdisj0, hzn, hyn, hb]
      with i ⟨hsep0, _⟩ hzi hyi hbi
    have sep : ∀ v : V, Separate (p (t i)) (u ++ (v, f) :: u') := fun _ => separate_update_label hsep0
    have heq : S (t i) (u ++ (antisymmDefectLabel o j d δ (zm (t i)) (ym (t i)) R μ ν, f) :: u') =
        zm (t i) * S (t i) (u ++ (H1, f) :: u') + ym (t i) * S (t i) (u ++ (H2, f) :: u') +
        (starRingEnd ℂ (zm (t i))) * S (t i) (u ++ (K1, f) :: u') +
        (starRingEnd ℂ (ym (t i))) * S (t i) (u ++ (K2, f) :: u') -
        S (t i) (u ++ (C0, f) :: u') := by
      have hlab : antisymmDefectLabel o j d δ (zm (t i)) (ym (t i)) R μ ν =
          zm (t i) • H1 + ym (t i) • H2 +
          (starRingEnd ℂ (zm (t i))) • K1 + (starRingEnd ℂ (ym (t i))) • K2 - C0 := by
        unfold antisymmDefectLabel
        change antisymmPart o j δ (zm (t i)) (ym (t i)) μ ν - C0 = _
        rw [antisymmPart_eq_sesquilinear]
      change (S ∘ t) i _ = _
      rw [hlab]
      exact linear_label_five hp' i u u' f hsep0 (zm (t i)) (ym (t i))
        (starRingEnd ℂ (zm (t i))) (starRingEnd ℂ (ym (t i))) H1 H2 K1 K2 C0
    rw [heq]
    have hzic : Tendsto (fun n => starRingEnd ℂ (zmn (t i) n)) atTop (𝓝 (starRingEnd ℂ (zm (t i)))) :=
      (Complex.continuous_conj.tendsto _).comp hzi
    have hyic : Tendsto (fun n => starRingEnd ℂ (ymn (t i) n)) atTop (𝓝 (starRingEnd ℂ (ym (t i)))) :=
      (Complex.continuous_conj.tendsto _).comp hyi
    have hlim_n := ((((hzi.mul (hcut (t i) _ (sep H1))).add
      (hyi.mul (hcut (t i) _ (sep H2)))).add
      (hzic.mul (hcut (t i) _ (sep K1)))).add
      (hyic.mul (hcut (t i) _ (sep K2)))).sub (hcut (t i) _ (sep C0))
    exact le_of_tendsto hlim_n.norm hbi
  exact squeeze_zero_norm' hm_le hη

/-! ## Step 3: Lattice difference-quotient curl form -/

/-- **Row 20 (lattice difference quotients → `LowerVariation.antisymmetric`):**
replaces `(d ρ (R σ), f)` on the finite lattices by `-(R σ, quotientTest f (p m / N m n) ρ)`,
using `differenceLimit` at each period and `WardPeriods.parts_word` in the continuum limit
(non-circularly, from `PeriodicLaws`, `WordLaws`, and `laws.derivative`). -/
theorem antisymmetricOnM_of_finite_difference
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (R : Fin 4 → V)
    (p : ℕ → ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (z y : ℂ)
    (hp : PeriodicLaws o p S) (hw : WordLaws W S)
    (hpos : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1))
        (Function.update u i v)) (pointsOf W k x (Function.update u i (d μ v))) 0)
    (hslot : ∀ m u u' v, ∃ L : ℕ → Test →L[ℂ] ℂ,
      ∀ n g, L n g = (F m n).value (p m) (βc m n) c (u ++ (v, g) :: u'))
    (hdiff : ∀ μ ν (u u' : Word V) (f : Test),
      LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ m in atTop, ∀ᶠ n in atTop,
          ‖(F m n).value (p m) (βc m n) c (u ++ (antisymmPart o j δ z y μ ν, f) :: u') +
            ∑ ρ, ∑ σ, orientation μ ν ρ σ *
              (F m n).value (p m) (βc m n) c
                (u ++ (R σ, quotientTest f (p m / N m n) ρ) :: u')‖ ≤ η m) :
    ∀ μ ν, NullOn W M (antisymmDefectLabel o j d δ z y R μ ν) := by
  obtain ⟨hs, hv⟩ := pointsFromWords V o W p S hp hw
  have _ := hc
  intro μ ν u u' f hM hdisj
  have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
  obtain ⟨η, hη, hb⟩ := hdiff μ ν u u' f hM hdisj0
  let A := antisymmPart o j δ z y μ ν
  let C0 := ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ)
  have hm_le : ∀ᶠ m in atTop,
      ‖S m (u ++ (A, f) :: u') +
        ∑ ρ, ∑ σ, orientation μ ν ρ σ *
          S m (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u')‖ ≤ η m := by
    filter_upwards [disjoined_eventually_separate hp.periods hdisj0, hb]
      with m ⟨hsep0, hcent⟩ hbm
    have hA_lim := hcut m (u ++ (A, f) :: u') (separate_update_label hsep0)
    have hswap : Separate (p m) ((u ++ u') ++ [(0, f)]) := separate_move_middle_end hsep0
    obtain ⟨δr, _, hK, hint, htest⟩ := Ward.supportRoom hswap (hcent (0, f) (by simp))
    have hρσ (ρ σ : Fin 4) :
        Tendsto (fun n => (F m n).value (p m) (βc m n) c
          (u ++ (R σ, quotientTest f (p m / N m n) ρ) :: u'))
          atTop (𝓝 (S m (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u'))) := by
      obtain ⟨L, hL⟩ := hslot m u u' (R σ)
      have hLK : ∀ g : Test, tsupport g ⊆ Metric.cthickening δr (tsupport f) →
          Tendsto (fun n => L n g) atTop (𝓝 (S m (u ++ (R σ, g) :: u'))) := by
        intro g hg
        obtain ⟨_, hsg⟩ := htest g hg
        have hsepg := separate_move_end_middle (v' := R σ) (hsg (R σ))
        simpa only [hL] using hcut m _ hsepg
      simpa only [hL] using quotient_limit L (fun g => S m (u ++ (R σ, g) :: u')) _ f ρ
        (fun n => p m / N m n) hK hint hLK
        (fun n => div_pos (hpos m) (by exact_mod_cast (N m n).pos))
        ((hN m).const_div_atTop (p m))
    have htot := hA_lim.add (tendsto_finsetSum Finset.univ fun ρ _ =>
      tendsto_finsetSum Finset.univ fun σ _ => (hρσ ρ σ).const_mul (orientation μ ν ρ σ))
    exact le_of_tendsto htot.norm hbm
  have hW_zero : W (u ++ (A, f) :: u') +
      ∑ ρ, ∑ σ, orientation μ ν ρ σ *
        W (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u') = 0 := by
    have hWlim : Tendsto (fun m => S m (u ++ (A, f) :: u') +
        ∑ ρ, ∑ σ, orientation μ ν ρ σ *
          S m (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u'))
        atTop (𝓝 (W (u ++ (A, f) :: u') +
          ∑ ρ, ∑ σ, orientation μ ν ρ σ *
            W (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u'))) :=
      (hw.limit _ (disjoined_update_label (v' := A) hdisj0)).add
        (tendsto_finsetSum Finset.univ fun ρ _ =>
          tendsto_finsetSum Finset.univ fun σ _ =>
            (hw.limit _ (disjoined_update_test (v' := R σ) hdisj0
              (SchwartzMap.tsupport_lineDerivOp_subset _ _))).const_mul (orientation μ ν ρ σ))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hWlim.norm hη hm_le)
  -- Rewrite the curl via `WardPeriods.parts_word` and middle-slot linearity.
  let w0 : Word V := u ++ (0, f) :: u'
  let k := w0.length
  let i : Fin k := ⟨u.length, by dsimp only [k, w0]; rw [List.length_append, List.length_cons]; omega⟩
  let lbl : Fin k → V := fun r => (w0.get r).1
  let tst : Fin k → Test := fun r => (w0.get r).2
  obtain ⟨hlbl_i, htst_i, hw_eq⟩ := slot_word_repr u u' 0 f
  change lbl i = 0 at hlbl_i
  change tst i = f at htst_i
  change ∀ (a : V) (g : Test),
    Words.word (Function.update lbl i a) (Function.update tst i g) = u ++ (a, g) :: u' at hw_eq
  have hdisj_w : Disjoined (Words.word lbl tst) := by
    have : Words.word lbl tst = w0 := by
      have := hw_eq (lbl i) (tst i)
      rw [Function.update_eq_self, Function.update_eq_self] at this
      simpa only [hlbl_i, htst_i] using this
    exact this.symm ▸ hdisj0
  have hsub_val : W (u ++ (A - C0, f) :: u') = W (u ++ (A, f) :: u') - W (u ++ (C0, f) :: u') := by
    have h1 := hw.limit _ (disjoined_update_label (v' := A) hdisj0)
    have h2 := hw.limit _ (disjoined_update_label (v' := C0) hdisj0)
    have h12 := hw.limit _ (disjoined_update_label (v' := A - C0) hdisj0)
    have heq : ∀ᶠ m in atTop,
        S m (u ++ (A - C0, f) :: u') = S m (u ++ (A, f) :: u') - S m (u ++ (C0, f) :: u') := by
      filter_upwards [disjoined_eventually_separate hp.periods hdisj0] with m ⟨hsep0, _⟩
      have := hp.linear_label m u u' (-1) C0 A f (separate_update_label hsep0)
      simpa [sub_eq_add_neg, add_comm] using this
    exact tendsto_nhds_unique (h12.congr' heq) (h1.sub h2)
  have hC0_val : W (u ++ (C0, f) :: u') =
      ∑ ρ, ∑ σ, orientation μ ν ρ σ * W (u ++ (d ρ (R σ), f) :: u') := by
    have hlhs : W (u ++ (C0, f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i C0) tst) := by
      have h := hw_eq C0 (tst i)
      rw [Function.update_eq_self, htst_i] at h
      rw [hv _ (disjoined_update_label (v' := C0) hdisj0), ← h]
    rw [hlhs, WardPeriods.value_sum hs hdisj_w i (fun ρ => ∑ σ, orientation μ ν ρ σ • d ρ (R σ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [WardPeriods.value_sum hs hdisj_w i (fun σ => orientation μ ν ρ σ • d ρ (R σ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hrhs : W (u ++ (d ρ (R σ), f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i (d ρ (R σ))) tst) := by
      have h := hw_eq (d ρ (R σ)) (tst i)
      rw [Function.update_eq_self, htst_i] at h
      rw [hv _ (disjoined_update_label (v' := d ρ (R σ)) hdisj0), ← h]
    rw [hrhs]
    simp only [Words.word, Periodic.Point.value_fn, MultilinearMap.map_update_smul, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hibp (ρ σ : Fin 4) :
      W (u ++ (d ρ (R σ), f) :: u') =
        -W (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u') := by
    have h1 : W (u ++ (d ρ (R σ), f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i (d ρ (R σ))) tst) := by
      have h := hw_eq (d ρ (R σ)) (tst i)
      rw [Function.update_eq_self, htst_i] at h
      rw [hv _ (disjoined_update_label (v' := d ρ (R σ)) hdisj0), ← h]
    have h2 : W (u ++ (R σ, ∂_{(EuclideanSpace.single ρ 1 : Space)} f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i (R σ))
          (Function.update tst i (∂_{(EuclideanSpace.single ρ 1 : Space)} f))) := by
      rw [hv _ (disjoined_update_test (v' := R σ) hdisj0 (SchwartzMap.tsupport_lineDerivOp_subset _ _)),
        ← hw_eq (R σ) _]
    rw [h1, h2]
    have hp' := WardPeriods.parts_word hs hdisj_w i
      (EuclideanSpace.single ρ 1 : Space)
      (Function.update lbl i (R σ)) (Function.update lbl i (d ρ (R σ)))
      (hd ρ (R σ) k i lbl)
    rwa [htst_i] at hp'
  change W (u ++ (A - C0, f) :: u') = 0
  rw [hsub_val, hC0_val]
  simp_rw [hibp, mul_neg, Finset.sum_neg_distrib]
  linear_combination hW_zero

end
end TargetWardSubspace
