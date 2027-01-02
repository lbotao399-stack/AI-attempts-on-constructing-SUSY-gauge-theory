import TargetWardSubspace.Common

/-!
# Row 19 (`laws.upper`, `laws.lower`, `laws.w_ne`): finite-cutoff gluino-variation transfer

First, proves exact finite-lattice identities directly from `Paper.step24`:
* `gamma_mul_half_false`: `(gamma ρ * gamma σ * half false) (Fin.castAdd 2 α) s = 0`.
* `gamma_mul_half_true`: `(gamma ρ * gamma σ * half true) (Fin.castAdd 2 α) s = (gamma ρ * gamma σ) (Fin.castAdd 2 α) s`.
* `lattice_variation_bilinear_false`: on every finite lattice `N`,
  `variation β x (Fin.castAdd 2 α) (fun U => latticeField x U (.bilinear false)) U = 0`.
* `lattice_variation_bilinear_true`: on every finite lattice `N`,
  `variation β x (Fin.castAdd 2 α) (fun U => latticeField x U (.bilinear true)) U = -(β:ℂ) • ∑ ρ, ∑ σ, ∑ s, (gamma ρ * gamma σ) (Fin.castAdd 2 α) s • latticeField x U (.strength ρ σ s)`.

Second, proves closed finite-cutoff-to-period-to-continuum transfer theorems into the exact
`TargetReconstruction.LowerLaws.{w_ne, upper, lower}` clauses, **strictly beside words of `M`**,
with an explicit uniform non-vanishing coefficient lower bound `0 < c₀ ≤ ‖w‖ ≤ C₁` for `w_ne`
(via `annulus_subseq` extracting a convergent subsequence with `w ≠ 0`!).

**What remains open:** the finite-cutoff gluino-variation breaking/renormalization estimates
beside words of `M`, and the uniform lower/upper bounds on the renormalized ratio `w m n`.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Exact finite-lattice identities from `Paper.step24` -/

/-- The left-handed projection of `gamma ρ * gamma σ * half false` vanishes identically. -/
theorem gamma_mul_half_false (ρ σ : Fin 4) (α : Fin 2) (s : Fin 4) :
    (gamma ρ * gamma σ * half false) (Fin.castAdd 2 α) s = 0 := by
  have hhalf : ∀ i j : Fin 4, half false i j = if i = j ∧ 2 ≤ i.val then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [half, gammaFive] <;> norm_num
  have hblock : ∀ μ : Fin 4, ∀ i j : Fin 4,
      (i.val < 2 ↔ j.val < 2) → gamma μ i j = 0 := by
    intro μ i j hij
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      simp [gamma, Matrix.of_apply] at hij ⊢
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hhalf k s]
  split_ifs with hks
  · rw [mul_one, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < 2
    · rw [hblock ρ (Fin.castAdd 2 α) l (by
        have hα : (Fin.castAdd 2 α).val < 2 := by simpa using α.isLt
        exact iff_of_true hα hl), zero_mul]
    · rw [hblock σ l k (iff_of_false hl (by omega)), mul_zero]
  · rw [mul_zero]

/-- On left-handed indices, `half true` acts as the identity on `gamma ρ * gamma σ`. -/
theorem gamma_mul_half_true (ρ σ : Fin 4) (α : Fin 2) (s : Fin 4) :
    (gamma ρ * gamma σ * half true) (Fin.castAdd 2 α) s =
      (gamma ρ * gamma σ) (Fin.castAdd 2 α) s := by
  have hhalf : ∀ i j : Fin 4, half true i j = if i = j ∧ i.val < 2 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [half, gammaFive] <;> norm_num
  have hblock : ∀ μ : Fin 4, ∀ i j : Fin 4,
      (i.val < 2 ↔ j.val < 2) → gamma μ i j = 0 := by
    intro μ i j hij
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      simp [gamma, Matrix.of_apply] at hij ⊢
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single s]
  · rw [hhalf s s]
    by_cases hs : s.val < 2
    · simp [hs]
    · simp only [hs, and_false, if_false, mul_zero]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < 2
      · rw [hblock ρ (Fin.castAdd 2 α) l (by
          have hα : (Fin.castAdd 2 α).val < 2 := by simpa using α.isLt
          exact iff_of_true hα hl), zero_mul]
      · rw [hblock σ l s (iff_of_false hl hs), mul_zero]
  · intro k _ hks
    rw [hhalf k s]
    simp [hks]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Exact consequence of `Paper.step24`: the left-handed lattice variation of the lower
bilinear `.bilinear false` vanishes identically on every finite lattice. -/
theorem lattice_variation_bilinear_false {N : ℕ+} (β : ℝ) (x : Lattice N) (α : Fin 2)
    (U : GaugeField (N*2)) :
    variation β x (Fin.castAdd 2 α) (fun V => latticeField x V (.bilinear false)) U = 0 := by
  rw [(step24 (N := N)).2.2.2.1 β x (Fin.castAdd 2 α) false U]
  simp only [gamma_mul_half_false, zero_smul, Finset.sum_const_zero, smul_zero]

/-- Exact consequence of `Paper.step24`: the left-handed lattice variation of the upper
bilinear `.bilinear true` yields `-(β : ℂ)` times the Euclidean `F_{ρσ} (γ^ρ γ^σ λ)_α` sum. -/
theorem lattice_variation_bilinear_true {N : ℕ+} (β : ℝ) (x : Lattice N) (α : Fin 2)
    (U : GaugeField (N*2)) :
    variation β x (Fin.castAdd 2 α) (fun V => latticeField x V (.bilinear true)) U =
      -(β : ℂ) • ∑ ρ, ∑ σ, ∑ s,
        (gamma ρ * gamma σ) (Fin.castAdd 2 α) s • latticeField x U (.strength ρ σ s) := by
  rw [(step24 (N := N)).2.2.2.1 β x (Fin.castAdd 2 α) true U]
  simp only [gamma_mul_half_true]

/-- The continuum target label `timed j (varied α)` expressed in terms of Euclidean gamma
matrices and `timed j (unit (.strength ρ σ s))`, with the exact factor
`(if ρ = 3 then 1 else I) * (if σ = 3 then 1 else I)` from
`diracGamma ν = (if ν = 3 then 1 else I) • gamma ν` (since `timeFactor` acts equally on both sides). -/
theorem timed_varied_eq (j : (Field → ℂ) →ₗ[ℂ] V) (α : Fin 2) :
    timed j (varied α) =
      ∑ ρ, ∑ σ, ∑ s,
        ((if ρ = 3 then 1 else I : ℂ) * (if σ = 3 then 1 else I : ℂ) *
          (gamma ρ * gamma σ) (Fin.castAdd 2 α) s) • timed j (unit (.strength ρ σ s)) := by
  have hg : ∀ ν, diracGamma ν = (if ν = 3 then 1 else I : ℂ) • gamma ν := fun ν => by
    by_cases hν : ν = 3 <;> simp [diracGamma, hν]
  simp only [varied, map_sum, map_smul]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [hg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Finite-cutoff-to-continuum transfer into `LowerLaws.{w_ne, upper, lower}` -/

/-- Exact finite-cutoff defect condition for `laws.upper` and `laws.lower` beside words of `M`,
with coefficient sequence `wmn m n` approximating the continuum coefficient `w`. -/
def FiniteUpperLowerDefectOnM (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ)
    (N : ℕ → ℕ → ℕ+) (F : ∀ m n, SiteFields o (N m n)) (M : Submodule ℂ V)
    (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (wmn : ℕ → ℕ → ℂ) : Prop :=
  (∀ α (u u' : Word V) (f : Test),
    LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          wmn m n * (F m n).value (p m) (βc m n) c (u ++ (j (varied α), f) :: u')‖ ≤ η m) ∧
  (∀ α (u u' : Word V) (f : Test),
    LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c (u ++ (δ α (j (unit (.bilinear false))), f) :: u')‖ ≤ η m)

/-- **Row 19 (annulus extraction → `∃ w, w ≠ 0 ∧ upper ∧ lower`):**
from a uniform annulus bound `0 < c₀ ≤ ‖wm m‖ ≤ C₁` on the period-level renormalization
coefficients `wm m` (limits of `wmn m n`), extracts a strictly monotone subsequence `t`
and a **nonzero** `w : ℂ` satisfying `LowerLaws.w_ne`, `LowerLaws.upper`, and `LowerLaws.lower`
strictly beside words of `M`. -/
theorem upperLowerFromFinite_annulus
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (wmn : ℕ → ℕ → ℂ) (wm : ℕ → ℂ) {c₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hp : Tendsto p atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hWlin : ∀ (u u' : Word V) (f : Test) (v1 v2 : V) (z : ℂ),
      Disjoined (u ++ (0, f) :: u') →
      W (u ++ (v1 - z • v2, f) :: u') = W (u ++ (v1, f) :: u') - z * W (u ++ (v2, f) :: u'))
    (hwlim : ∀ᶠ m in atTop, Tendsto (fun n => wmn m n) atTop (𝓝 (wm m)))
    (hann : ∀ᶠ m in atTop, c₀ ≤ ‖wm m‖ ∧ ‖wm m‖ ≤ C₁)
    (hdef : FiniteUpperLowerDefectOnM o p c βc N F M j δ wmn) :
    ∃ (w : ℂ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => wm (t i)) atTop (𝓝 w) ∧
      w ≠ 0 ∧
      (∀ α, NullOn W M (δ α (j (unit (.bilinear true))) - w • j (varied α))) ∧
      (∀ α, NullOn W M (δ α (j (unit (.bilinear false))))) := by
  obtain ⟨t, w, ht, hwt, hwne⟩ := annulus_subseq hc₀ hann
  refine ⟨w, t, ht, hwt, hwne, ?_, ?_⟩
  · intro α u u' f hM hdisj
    have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
    have hdisj1 : Disjoined (u ++ (δ α (j (unit (.bilinear true))), f) :: u') :=
      disjoined_update_label hdisj
    have hdisj2 : Disjoined (u ++ (j (varied α), f) :: u') :=
      disjoined_update_label hdisj
    obtain ⟨η, hη, hb⟩ := hdef.1 α u u' f hM hdisj0
    rw [hWlin u u' f _ _ w hdisj0]
    have hm_le : ∀ᶠ i in atTop,
        ‖S (t i) (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          wm (t i) * S (t i) (u ++ (j (varied α), f) :: u')‖ ≤ η (t i) := by
      filter_upwards [disjoined_eventually_separate (hp.comp ht.tendsto_atTop) hdisj0,
        ht.tendsto_atTop.eventually hwlim,
        ht.tendsto_atTop.eventually hb] with i ⟨hsep0, _⟩ hwi hbi
      have hsep1 := separate_update_label (v' := δ α (j (unit (.bilinear true)))) hsep0
      have hsep2 := separate_update_label (v' := j (varied α)) hsep0
      exact le_of_tendsto ((hcut (t i) _ hsep1).sub (hwi.mul (hcut (t i) _ hsep2))).norm hbi
    have hWlim : Tendsto (fun i =>
        S (t i) (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          wm (t i) * S (t i) (u ++ (j (varied α), f) :: u'))
        atTop (𝓝 (W (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          w * W (u ++ (j (varied α), f) :: u'))) :=
      ((hlim _ hdisj1).comp ht.tendsto_atTop).sub
        (hwt.mul ((hlim _ hdisj2).comp ht.tendsto_atTop))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hWlim.norm (hη.comp ht.tendsto_atTop) hm_le)
  · intro α u u' f hM hdisj
    have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
    obtain ⟨η, hη, hb⟩ := hdef.2 α u u' f hM hdisj0
    have hfn : ∀ᶠ m in atTop,
        Tendsto (fun n => (F m n).value (p m) (βc m n) c
          (u ++ (δ α (j (unit (.bilinear false))), f) :: u'))
          atTop (𝓝 (S m (u ++ (δ α (j (unit (.bilinear false))), f) :: u'))) := by
      filter_upwards [disjoined_eventually_separate hp hdisj] with m ⟨hsep, _⟩
      exact hcut m _ hsep
    exact double_limit_zero hfn (hlim _ hdisj) hη hb

/-- **Row 19 (fixed limit `w` → exact `LowerLaws.{w_ne, upper, lower}`):**
when `wm m → w` already holds with uniform lower bound `0 < c₀ ≤ ‖wm m‖`, no extra
subsequence is needed. -/
theorem upperLowerFromFinite
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (wmn : ℕ → ℕ → ℂ) (wm : ℕ → ℂ) (w : ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hp : Tendsto p atTop atTop)
    (hcut : ∀ m w', Separate (p m) w' →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w') atTop (𝓝 (S m w')))
    (hlim : ∀ w', Disjoined w' → Tendsto (fun m => S m w') atTop (𝓝 (W w')))
    (hWlin : ∀ (u u' : Word V) (f : Test) (v1 v2 : V) (z : ℂ),
      Disjoined (u ++ (0, f) :: u') →
      W (u ++ (v1 - z • v2, f) :: u') = W (u ++ (v1, f) :: u') - z * W (u ++ (v2, f) :: u'))
    (hwlim : ∀ᶠ m in atTop, Tendsto (fun n => wmn m n) atTop (𝓝 (wm m)))
    (hwm : Tendsto wm atTop (𝓝 w))
    (hlo : ∀ᶠ m in atTop, c₀ ≤ ‖wm m‖)
    (hdef : FiniteUpperLowerDefectOnM o p c βc N F M j δ wmn) :
    w ≠ 0 ∧
      (∀ α, NullOn W M (δ α (j (unit (.bilinear true))) - w • j (varied α))) ∧
      (∀ α, NullOn W M (δ α (j (unit (.bilinear false))))) := by
  have hlo_w : c₀ ≤ ‖w‖ := ge_of_tendsto hwm.norm hlo
  have hwne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hlo_w; linarith
  refine ⟨hwne, ?_, ?_⟩
  · intro α u u' f hM hdisj
    have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
    obtain ⟨η, hη, hb⟩ := hdef.1 α u u' f hM hdisj0
    rw [hWlin u u' f _ _ w hdisj0]
    have hm_le : ∀ᶠ m in atTop,
        ‖S m (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          wm m * S m (u ++ (j (varied α), f) :: u')‖ ≤ η m := by
      filter_upwards [disjoined_eventually_separate hp hdisj0, hwlim, hb]
        with m ⟨hsep0, _⟩ hwm' hbm
      have hsep1 := separate_update_label (v' := δ α (j (unit (.bilinear true)))) hsep0
      have hsep2 := separate_update_label (v' := j (varied α)) hsep0
      exact le_of_tendsto ((hcut m _ hsep1).sub (hwm'.mul (hcut m _ hsep2))).norm hbm
    have hWlim : Tendsto (fun m =>
        S m (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          wm m * S m (u ++ (j (varied α), f) :: u'))
        atTop (𝓝 (W (u ++ (δ α (j (unit (.bilinear true))), f) :: u') -
          w * W (u ++ (j (varied α), f) :: u'))) :=
      (hlim _ (disjoined_update_label hdisj)).sub (hwm.mul (hlim _ (disjoined_update_label hdisj)))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hWlim.norm hη hm_le)
  · intro α u u' f hM hdisj
    have hdisj0 : Disjoined (u ++ (0, f) :: u') := disjoined_update_label hdisj
    obtain ⟨η, hη, hb⟩ := hdef.2 α u u' f hM hdisj0
    have hfn : ∀ᶠ m in atTop,
        Tendsto (fun n => (F m n).value (p m) (βc m n) c
          (u ++ (δ α (j (unit (.bilinear false))), f) :: u'))
          atTop (𝓝 (S m (u ++ (δ α (j (unit (.bilinear false))), f) :: u'))) := by
      filter_upwards [disjoined_eventually_separate hp hdisj] with m ⟨hsep, _⟩
      exact hcut m _ hsep
    exact double_limit_zero hfn (hlim _ hdisj) hη hb

/-- Helper: derive `hWlin` (middle-slot subtraction linearity of `W`) from `PeriodicLaws` and
`WordLaws`, without any circularity. -/
theorem word_sub_smul_of_periodic {o : Ops V} {p : ℕ → ℝ} {S : ℕ → Word V → ℂ} {W : Word V → ℂ}
    (hp : PeriodicLaws o p S) (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (u u' : Word V) (f : Test) (v1 v2 : V) (z : ℂ) (hd : Disjoined (u ++ (0, f) :: u')) :
    W (u ++ (v1 - z • v2, f) :: u') = W (u ++ (v1, f) :: u') - z * W (u ++ (v2, f) :: u') := by
  have h1 := hlim _ (disjoined_update_label (v' := v1) hd)
  have h2 := hlim _ (disjoined_update_label (v' := v2) hd)
  have h12 := hlim _ (disjoined_update_label (v' := v1 - z • v2) hd)
  have heq : ∀ᶠ m in atTop,
      S m (u ++ (v1 - z • v2, f) :: u') =
        S m (u ++ (v1, f) :: u') - z * S m (u ++ (v2, f) :: u') := by
    filter_upwards [disjoined_eventually_separate hp.periods hd] with m ⟨hsep0, _⟩
    have := hp.linear_label m u u' (-z) v2 v1 f (separate_update_label hsep0)
    simpa [sub_eq_add_neg, add_comm, neg_mul] using this
  exact tendsto_nhds_unique (h12.congr' heq) (h1.sub (h2.const_mul z))

end
end TargetWardSubspace
