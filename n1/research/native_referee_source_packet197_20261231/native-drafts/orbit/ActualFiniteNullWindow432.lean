import ActualHighProfileRetune432
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.Module.Basic

/-! Earliest finite actual high-null/tuned-column supplier:
the literal packet169 window error P^C R^(-1/2) tends to zero,
actual retained coordinate entries force an invertible finite
normalized matrix, and transported finite donor residuals vanish
beside each fixed spectator. No free polynomial is identified
with an interacting null merely by its free rank. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Actual source window: lambda=1+loglog x, P=exp(lambda^3),
R≥exp(lambda^(7/2)). For every fixed C, this is a decaying error,
with genuine uniform margin, rather than a numerical free rank. -/
theorem actualWindowErrorBound (λ R C : ℝ) (hλ : 0<λ)
    (hR : Real.exp (λ^(7/2:ℝ)) ≤ R)
    (hC : 4*C ≤ λ^(1/2:ℝ)) :
    (Real.exp (λ^3))^C * R^(-1/2:ℝ) ≤
      Real.exp (-(λ^(7/2:ℝ))/4) := by
  have hs : R^(-1/2:ℝ) ≤ (Real.exp (λ^(7/2:ℝ)))^(-1/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hR (by norm_num)
  calc
    _ ≤ (Real.exp (λ^3))^C *
        (Real.exp (λ^(7/2:ℝ)))^(-1/2:ℝ) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp (λ^3*C + λ^(7/2:ℝ)*(-1/2)) := by
      rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hpow : λ^3 * λ^(1/2:ℝ)=λ^(7/2:ℝ) := by
        rw [← Real.rpow_natCast λ 3,← Real.rpow_add hλ]
        congr 1
        norm_num
      have hh := mul_le_mul_of_nonneg_left hC (pow_nonneg hλ.le _)
      rw [hpow] at hh
      linarith

theorem actualWindowErrorTendsto (λ R : ℕ → ℝ) (C : ℝ)
    (hl : Tendsto λ atTop atTop)
    (hR : ∀ᶠ q in atTop, Real.exp ((λ q)^(7/2:ℝ)) ≤ R q) :
    Tendsto (fun q => (Real.exp ((λ q)^3))^C * (R q)^(-1/2:ℝ))
      atTop (𝓝 0) := by
  have hroot := (Real.tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).comp hl
  have hp := (Real.tendsto_rpow_atTop (show 0<(7/2:ℝ) by norm_num)).comp hl
  rw [Metric.tendsto_nhds]
  intro e he
  have hlast : ∀ᶠ q in atTop, Real.exp (-((λ q)^(7/2:ℝ))/4)<e := by
    filter_upwards [hp.eventually_gt_atTop (-(4*Real.log e))] with q hq
    rw [← Real.exp_log he]
    exact Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [hl.eventually_gt_atTop 0,hR,hroot.eventually_ge_atTop (4*C),
    hlast] with q hq hRq hCq hlastq
  have hh := actualWindowErrorBound (λ q) (R q) C hq hRq hCq
  have hpos : 0 ≤ (Real.exp ((λ q)^3))^C * (R q)^(-1/2:ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg (le_trans (Real.exp_pos _).le hRq) _)
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hpos] using
    lt_of_le_of_lt hh hlastq

/-- Actual finite entry errors on the chosen reference basis
produce an operator bound in its literal normalized coordinates.
This uses the sum of all d measured column coefficients, so the
fixed finite dimension is counted once. -/
theorem actualEntryErrorOperator {d : ℕ}
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (δ : ℝ) (hδ : 0≤δ)
    (entry : ∀ i j, ‖A (Pi.single i 1) j-(Pi.single i 1 : Fin d → ℂ) j‖≤δ)
    (a : Fin d → ℂ) : ‖A a-a‖ ≤ (d:ℝ)*δ*‖a‖ := by
  classical
  have hsum : (∑ i : Fin d, a i • (Pi.single i 1 : Fin d → ℂ))=a := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',
      mul_one]
  have hdiff (j : Fin d) :
      (A a-a) j = ∑ i, a i *
        (A (Pi.single i 1) j-(Pi.single i 1 : Fin d → ℂ) j) := by
    have h1 := congrArg (fun x : Fin d → ℂ => A x j) hsum
    have h2 := congrArg (fun x : Fin d → ℂ => x j) hsum
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
    change A a j-a j=_
    rw [← h1,← h2,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  rw [hdiff]
  calc
    _ ≤ ∑ i, ‖a i * (A (Pi.single i 1) j-
        (Pi.single i 1 : Fin d → ℂ) j)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖a‖ * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm a i) (entry i j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

/-- Actual measured normalized columns, with the explicit
packet169 window error, are eventually invertible, uniformly in
the finitely many (indeed arbitrary indexed) physical root columns.
No separate assumption of operator smallness. -/
theorem actualWindowColumnsInvertible {d : ℕ} {Root : Type}
    (A : ℕ → Root → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (λ R : ℕ → ℝ) (C : ℝ)
    (hl : Tendsto λ atTop atTop)
    (hR : ∀ᶠ q in atTop, Real.exp ((λ q)^(7/2:ℝ)) ≤ R q)
    (entry : ∀ᶠ q in atTop, ∀ o i j,
      ‖A q o (Pi.single i 1) j-(Pi.single i 1 : Fin d → ℂ) j‖ ≤
        (Real.exp ((λ q)^3))^C * (R q)^(-1/2:ℝ)) :
    ∀ᶠ q in atTop, ∀ o v, ∃ a, A q o a=v ∧ ‖a‖≤2*‖v‖ := by
  let err : ℕ → ℝ := fun q =>
    (Real.exp ((λ q)^3))^C * (R q)^(-1/2:ℝ)
  have he : Tendsto err atTop (𝓝 0) :=
    actualWindowErrorTendsto λ R C hl hR
  have hd : Tendsto (fun q=> (d:ℝ)*err q) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (d:ℝ))).mul he
  filter_upwards [entry,hR,hd.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with q hq hRq hsmall
  intro o v
  apply actualNormalizedColumnInverse
  intro a
  have hpos : 0≤err q := mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
    (Real.rpow_nonneg (le_trans (Real.exp_pos _).le hRq) _)
  exact (actualEntryErrorOperator (A q o) (err q) hpos (hq o) a).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hsmall) (norm_nonneg _))

/-- Actual finite-null donor rank lower bound from the actual
measured normalized donor columns. P is the fixed left read on the
reference finite coordinates, and D_i the ACTUAL retained donor
coefficients including all derivative-profile slots. The conclusion
is about these D_i, not about an abstract free null basis. -/
theorem actualDonorIndependence {d : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W]
    (P : W →ₗ[ℂ] (Fin d → ℂ)) (D : Fin d → W)
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (hA : ∀ i, A (Pi.single i 1)=P (D i))
    (hs : ∀ a, ‖A a-a‖≤(1/2:ℝ)*‖a‖) :
    LinearIndependent ℂ D := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro a b hab
  have he (x : Fin d → ℂ) : A x = P (Fintype.linearCombination ℂ D x) := by
    have hsum : (∑ i : Fin d, x i • (Pi.single i 1 : Fin d → ℂ))=x := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',
        mul_one]
    nth_rw 1 [← hsum]
    simp only [map_sum,map_smul,hA,Fintype.linearCombination_apply]
  have h0 : A (a-b)=0 := by
    rw [map_sub,he a,he b,hab,sub_self]
  have hh := hs (a-b)
  rw [h0,zero_sub,norm_neg] at hh
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [norm_nonneg (a-b)]

/-- Finite actual common-law row convergence on moving coefficient
vectors follows from the fixed literal coordinate rows. There is no
assumption of a uniformly convergent whole operator or changing law. -/
theorem actualFiniteRowLimit {d : ℕ}
    (A : ℕ → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (a : ℕ → (Fin d → ℂ)) (A∞ : (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (a∞ : Fin d → ℂ)
    (ha : Tendsto a atTop (𝓝 a∞))
    (hrow : ∀ i, Tendsto (fun q=> A q (Pi.single i 1)) atTop
      (𝓝 (A∞ (Pi.single i 1)))) :
    Tendsto (fun q=> A q (a q)) atTop (𝓝 (A∞ a∞)) := by
  have expand (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℂ) :
      L v = ∑ i, v i * L (Pi.single i 1) := by
    have hsum : (∑ i : Fin d, v i • (Pi.single i 1 : Fin d → ℂ))=v := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',
        mul_one]
    nth_rw 1 [← hsum]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [expand]
  apply tendsto_finsetSum
  intro i _
  exact ((continuous_apply i).continuousAt.tendsto.comp ha).mul (hrow i)

/-- Exact smallness of the original fixed-scale donor residual
M^{-p}+exp(-c M), where p=1−2epsilon>0 and c is the fixed
physical gap times L0/a_s. These parameters are fixed before
the cutoff limit; no moving spectator distance. -/
theorem actualDonorResidualTendsto (M : ℕ → ℝ) (p c C : ℝ)
    (hM : Tendsto M atTop atTop) (hp : 0<p) (hc : 0<c) :
    Tendsto (fun q=> C*((M q)^(-p)+Real.exp (-c*M q))) atTop (𝓝 0) := by
  have hpoly := (Real.tendsto_rpow_neg_atTop hp).comp hM
  have hexp : Tendsto (fun q=> Real.exp (-c*M q)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hM.eventually_gt_atTop (-(Real.log e)/c)] with q hq
    have hlt : -c*M q < Real.log e := by
      have h := (div_lt_iff₀ hc).mp hq
      linarith
    have hh : Real.exp (-c*M q)<e := by
      rw [← Real.exp_log he]
      exact Real.exp_lt_exp.mpr hlt
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hh
  simpa only [zero_add,mul_zero] using
    (tendsto_const_nhds (x := C)).mul (hpoly.add hexp)

/-- Literal native finite selected-null row: fixed physical
reference-coordinate donor a_q (including full derivative-profile
slots), finite centered spectator evaluation A_q on the SAME law,
and actual donor residual. Each fixed separated W is one such
finite row. In the limit it vanishes on the limiting donor a∞,
with no appeal to free rank. This is the actual lower-null
direction before the short-distance upper-rank comparison. -/
theorem actualFiniteNullResidualLimit {d : ℕ}
    (A : ℕ → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (a : ℕ → (Fin d → ℂ)) (A∞ : (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (a∞ : Fin d → ℂ)
    (ha : Tendsto a atTop (𝓝 a∞))
    (hrow : ∀ i, Tendsto (fun q=> A q (Pi.single i 1)) atTop
      (𝓝 (A∞ (Pi.single i 1))))
    (M : ℕ → ℝ) (p c C : ℝ)
    (hM : Tendsto M atTop atTop) (hp : 0<p) (hc : 0<c)
    (residual : ∀ᶠ q in atTop, ‖A q (a q)‖≤
      C*((M q)^(-p)+Real.exp (-c*M q))) :
    A∞ a∞=0 :=
  tendsto_nhds_unique (actualFiniteRowLimit A a A∞ a∞ ha hrow)
    (squeeze_zero_norm' residual (actualDonorResidualTendsto M p c C hM hp hc))

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualWindowErrorTendsto
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualEntryErrorOperator
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualWindowColumnsInvertible
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualDonorIndependence
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualFiniteRowLimit
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualFiniteNullResidualLimit
