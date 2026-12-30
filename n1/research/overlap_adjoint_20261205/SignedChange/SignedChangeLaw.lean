import SignedChangeScale

/-!
# Normalization of positive weights on an arbitrary common law
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {P Q K : ℝ}

theorem cross_point {x y : ℝ} (hp : P ≤ K*Q) (hq : Q ≤ K*P)
    (hx : x ≤ K*y) (hy : y ≤ K*x) :
    (K^2-1)*|x*Q-y*P| ≤ (K^2+1)*(x*Q+y*P) - 2*K*(x*P+y*Q) := by
  rcases le_total (y*P) (x*Q) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hy)]

theorem cross_integral (hx : Integrable X μ) (hy : Integrable Y μ)
    (hp : (∫ t, X t ∂μ) = P) (hq : (∫ t, Y t ∂μ) = Q)
    (hk : 1 ≤ K) (h : ∀ᵐ t ∂μ, X t ≤ K*Y t ∧ Y t ≤ K*X t) :
    (K^2-1)*(∫ t, |X t*Q-Y t*P| ∂μ) ≤ 2*(K-1)^2*(P*Q) := by
  have h1 : P ≤ K*Q := by
    rw [←hp,←hq,←integral_const_mul]
    exact integral_mono_ae hx (hy.const_mul _) (h.mono (fun _ ht => ht.1))
  have h2 : Q ≤ K*P := by
    rw [←hp,←hq,←integral_const_mul]
    exact integral_mono_ae hy (hx.const_mul _) (h.mono (fun _ ht => ht.2))
  have h3 := ((hx.mul_const Q).sub (hy.mul_const P)).abs.const_mul (K^2-1)
  have h4 : Integrable (fun t => (K^2+1)*(X t*Q+Y t*P)) μ := ((hx.mul_const Q).add (hy.mul_const P)).const_mul (K^2+1)
  have h5 : Integrable (fun t => 2*K*(X t*P+Y t*Q)) μ := ((hx.mul_const P).add (hy.mul_const Q)).const_mul (2*K)
  have h6 : (∫ t, (K^2-1)*|X t*Q-Y t*P| ∂μ) ≤
      ∫ t, (K^2+1)*(X t*Q+Y t*P) - 2*K*(X t*P+Y t*Q) ∂μ :=
    integral_mono_ae h3 (h4.sub h5) (h.mono fun _ ht => cross_point h1 h2 ht.1 ht.2)
  rw [integral_const_mul,integral_sub h4 h5,integral_const_mul,integral_const_mul,
    integral_add (hx.mul_const Q) (hy.mul_const P),integral_add (hx.mul_const P) (hy.mul_const Q),
    integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const,hp,hq] at h6
  linarith only [h6,mul_nonneg (zero_le_one.trans hk) (sq_nonneg (P-Q))]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.cross_point
#print axioms XuGap.MagneticGrid.SignedCell.cross_integral

/-!
# The sharp comparison after division by the two original denominators
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {P Q K : ℝ}

theorem normalized_comparison (hx : Integrable X μ) (hy : Integrable Y μ)
    (hp : (∫ t, X t ∂μ) = P) (hq : (∫ t, Y t ∂μ) = Q) (hP : 0 < P) (hQ : 0 < Q)
    (hk : 1 ≤ K) (h : ∀ᵐ t ∂μ, X t ≤ K*Y t ∧ Y t ≤ K*X t) :
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ 2*(K-1)/(K+1) := by
  rcases hk.eq_or_lt with he|hgt
  · subst K
    have he' : X =ᵐ[μ] Y := h.mono (fun t ht => by
      exact le_antisymm (ht.1.trans_eq (one_mul _)) (ht.2.trans_eq (one_mul _)))
    have hPQ := hp.symm.trans ((integral_congr_ae he').trans hq)
    rw [hPQ,integral_congr_ae (show (fun t => |X t/Q-Y t/Q|) =ᵐ[μ] fun _ => 0 from
      he'.mono fun t ht => by simp [ht])]
    simp
  have h1 := cross_integral hx hy hp hq hgt.le h
  have h2 : ∀ t, |X t/P-Y t/Q| = |X t*Q-Y t*P| / (P*Q) := by
    intro t
    rw [div_sub_div _ _ hP.ne' hQ.ne',abs_div,abs_of_pos (mul_pos hP hQ),mul_comm P (Y t)]
  simp_rw [h2]
  rw [integral_div,div_le_div_iff₀ (mul_pos hP hQ) (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hgt)
  linarith only [h1]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.normalized_comparison

/-!
# A comparison uniform in every finite choice of scales
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {G : ℝ}
variable [NeZero L]

def comparisonCost (d : ℝ) := 2*(Real.exp d-1)/(Real.exp d+1)

def productWeight (s : Finset ℕ) (g : Ω → ℝ) (X : ℕ → Ω → ℝ) (t : Ω) :=
  g t * ∏ j ∈ s, X j t

theorem product_law (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G)
    (B : ℝ) (hm : 0 < m) {X Y : ℕ → Ω → ℝ} (s : Finset ℕ) {g : Ω → ℝ}
    (hw : ∀ᵐ t ∂μ, 0 ≤ g t ∧ ∀ j ∈ s, 0 < X j t ∧ 0 < Y j t ∧
      |Real.log (X j t)-Real.log (Y j t)| ≤ pressureChange L (m*L^j) b B G)
    (hx : Integrable (productWeight s g X) μ) (hy : Integrable (productWeight s g Y) μ)
    (hp : 0 < ∫ t, productWeight s g X t ∂μ) (hq : 0 < ∫ t, productWeight s g Y t ∂μ) :
    let P := ∫ t, productWeight s g X t ∂μ
    let Q := ∫ t, productWeight s g Y t ∂μ
    (∫ t, |productWeight s g X t/P-productWeight s g Y t/Q| ∂μ) ≤
      comparisonCost (∑' j : ℕ, pressureChange L (m*L^j) b B G) := by
  apply normalized_comparison hx hy rfl rfl hp hq
    (Real.one_le_exp (tsum_nonneg fun j => pressureChange_nonneg L (m*L^j) b B hg))
  exact hw.mono (fun t ht => scale_product hb hL hg B hm (X:=fun j => X j t) (Y:=fun j => Y j t)
    s ht.1 ht.2)

theorem comparison_limit (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G) (B : ℝ) :
    Tendsto (fun m : ℕ => comparisonCost (∑' j : ℕ, pressureChange L (m*L^j) b B G)) atTop (𝓝 0) := by
  have hc : Continuous comparisonCost := by
    unfold comparisonCost
    exact (continuous_const.mul (Real.continuous_exp.sub continuous_const)).div
      (Real.continuous_exp.add continuous_const) (fun _ => by positivity)
  have h := hc.continuousAt.tendsto.comp (pressure_limit hb hL hg B)
  simpa only [Function.comp_def,show comparisonCost 0 = 0 by simp [comparisonCost]] using h

theorem bounded_read {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    {F : Ω → ℂ} {M d : ℝ} (hM : 0 ≤ M) (hF : ∀ᵐ t ∂μ, ‖F t‖ ≤ M)
    (hf : Integrable (fun t => p t • F t) μ) (hg : Integrable (fun t => q t • F t) μ)
    (hd : (∫ t, |p t-q t| ∂μ) ≤ d) :
    ‖(∫ t, p t • F t ∂μ)-(∫ t, q t • F t ∂μ)‖ ≤ M*d := by
  rw [←integral_sub hf hg]
  have hn : Integrable (fun t => M*|p t-q t|) μ := (hp.sub hq).abs.const_mul _
  apply (norm_integral_le_of_norm_le hn (hF.mono ?_)).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd hM
  · intro t ht
    rw [←sub_smul,norm_smul,Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.comparisonCost
#print axioms XuGap.MagneticGrid.SignedCell.productWeight
#print axioms XuGap.MagneticGrid.SignedCell.product_law
#print axioms XuGap.MagneticGrid.SignedCell.comparison_limit
#print axioms XuGap.MagneticGrid.SignedCell.bounded_read
