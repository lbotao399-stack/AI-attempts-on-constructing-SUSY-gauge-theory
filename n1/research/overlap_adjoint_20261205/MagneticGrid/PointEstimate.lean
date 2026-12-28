import SixthMoment

/-!
# Pointwise estimate for the actual smooth comparison band

The localized equation has a regular right side w and a rough error e.
Pay two forward differences on w and none on e. The constant frequency
is estimated directly in terms of the original column v.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset XuGap.NativeFourier947 XuGap.NativeSmoothBandGradient947
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
open XuGap.NativeFourierParseval947 XuGap.NativeFourierInverse947
open XuGap.NativeFourierGradient947 XuGap.NativeOverlapGradientSymbol947
open XuGap.MagneticSpin947 XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandSpin947

variable {N : ℕ} [NeZero N]

def secondEnergy (v : Site (N:=N) → Spin) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ x, ‖forwardDifference (forwardDifference v i) j x‖^2

theorem second_parseval (v : Site (N:=N) → Spin) :
    (N:ℝ)^4 * secondEnergy v = ∑ k, (freqEnergy k * ‖transform v k‖)^2 := by
  rw [secondEnergy, mul_sum]
  simp_rw [frequency_energy]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [transform_difference, norm_smul, mul_pow, centered_forward_symbol]
  rw [← mul_sum, ← sum_mul, ← mul_sum]
  unfold freqEnergy wilsonT
  ring

def gradientConstant : ℝ := 16*Real.pi^2+16*(Real.pi^2/2+128*Real.pi^2*axisSum^4)^2

theorem row_split (m : ℕ) (v w e : Site (N:=N) → Spin)
    (eq : smoothFreeNative m v = w + e) (k : Site (N:=N)) (hk : k ≠ 0) :
    ‖transform v k‖ ≤ Real.sqrt gradientConstant *
      (Real.sqrt ((freqEnergy k)⁻¹^3) * (freqEnergy k * ‖transform w k‖) +
        Real.sqrt (freqEnergy k)⁻¹ * ‖transform e k‖) := by
  have hf : 0 < freqEnergy k := freq_positive k hk
  have hg : 0 ≤ gradientConstant := by unfold gradientConstant; positivity
  have p : transform (smoothFreeNative m v) k =
      smoothBandOperator m (centeredMomentum k) (transform v k) := transform_inverse _ _
  have a : freqEnergy k * ‖transform v k‖^2 ≤
      gradientConstant * ‖transform (smoothFreeNative m v) k‖^2 := by
    rw [p]
    exact smoothBandGradient_uniform m _ (centeredMomentum_bound k) _
  have add : transform (smoothFreeNative m v) k = transform w k + transform e k := by
    simp [eq,transform,smul_add,sum_add_distrib]
  rw [add] at a
  have h : Real.sqrt (freqEnergy k) * ‖transform v k‖ ≤
      Real.sqrt gradientConstant * (‖transform w k‖ + ‖transform e k‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hf.le,Real.sq_sqrt hg]
    exact a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _) hg)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hf)
  refine h.trans_eq ?_
  have h1 : Real.sqrt (freqEnergy k) * Real.sqrt (freqEnergy k)⁻¹ = 1 := by
    rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hf)]
  have h2 : Real.sqrt (freqEnergy k) * Real.sqrt ((freqEnergy k)⁻¹^3) * freqEnergy k = 1 := by
    have he : freqEnergy k * (freqEnergy k)⁻¹^3 = ((freqEnergy k)⁻¹)^2 := by
      field_simp
      ring
    rw [←Real.sqrt_mul hf.le,he,Real.sqrt_sq (by positivity),inv_mul_cancel₀ hf.ne']
  rw [mul_left_comm (Real.sqrt (freqEnergy k)) (Real.sqrt gradientConstant)]
  congr 1
  rw [mul_add, ←mul_assoc, ←mul_assoc, ←mul_assoc, h2, h1, one_mul,one_mul]

theorem row_zero (v : Site (N:=N) → Spin) (x : Site (N:=N)) :
    (N:ℝ)^4 * ‖v x‖ ≤ ‖transform v 0‖ +
      ∑ k ∈ (univ : Finset (Site (N:=N))).erase 0, ‖transform v k‖ := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  conv_lhs => rw [←inverse_transform v x]
  unfold inverseTransform
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,
    mul_inv_cancel_left₀ (by positivity),add_comm,sum_erase_add _ _ (mem_univ _)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => by rw [norm_smul,character_norm,one_mul])

private theorem weighted_sum_sq {ι : Type*} [Fintype ι] (S : Finset ι)
    (f g : ι → ℝ) {C : ℝ} (pos : ∀ i, 0 ≤ f i) (tot : (∑ i ∈ S, f i) ≤ C) :
    (∑ i ∈ S, Real.sqrt (f i) * g i)^2 ≤ C * ∑ i, (g i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i)) g
  simp_rw [Real.sq_sqrt (pos _)] at h
  exact h.trans (mul_le_mul tot
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun i _ => pos i).trans tot))

theorem point_estimate (m : ℕ) (v w e : Site (N:=N) → Spin)
    (eq : smoothFreeNative m v = w + e) (x : Site (N:=N)) :
    (N:ℝ)^4 * ‖v x‖^2 ≤ 3 * (∑ y, ‖v y‖^2) +
      15/128 * gradientConstant * (N:ℝ)^6 * secondEnergy w +
      15 * gradientConstant * (N:ℝ)^4 * ∑ y, ‖e y‖^2 := by
  classical
  let S := (univ : Finset (Site (N:=N))).erase 0
  let a := ‖transform v 0‖
  let b := ∑ k ∈ S, Real.sqrt ((freqEnergy k)⁻¹^3) * (freqEnergy k * ‖transform w k‖)
  let d := ∑ k ∈ S, Real.sqrt (freqEnergy k)⁻¹ * ‖transform e k‖
  let K := Real.sqrt gradientConstant
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hg : 0 ≤ gradientConstant := by unfold gradientConstant; positivity
  have ha : a^2 ≤ (N:ℝ)^4 * ∑ y, ‖v y‖^2 := by
    rw [←transform_parseval]
    exact single_le_sum (f := fun k => ‖transform v k‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hb : b^2 ≤ 5/128 * (N:ℝ)^6 * ((N:ℝ)^4 * secondEnergy w) := by
    rw [second_parseval]
    exact weighted_sum_sq S (fun k => (freqEnergy k)⁻¹^3)
      (fun k => freqEnergy k * ‖transform w k‖)
      (fun k => pow_nonneg (inv_nonneg.mpr (freqEnergy_nonneg k)) 3) inverse_sixth
  have hd : d^2 ≤ 5 * (N:ℝ)^4 * ((N:ℝ)^4 * ∑ y, ‖e y‖^2) := by
    rw [←transform_parseval]
    exact weighted_sum_sq S (fun k => (freqEnergy k)⁻¹) (fun k => ‖transform e k‖)
      (fun k => inv_nonneg.mpr (freqEnergy_nonneg k)) inverse_energy_sum
  have ht : (N:ℝ)^4 * ‖v x‖ ≤ a + K * (b+d) := by
    refine (row_zero v x).trans (add_le_add le_rfl ?_)
    unfold b d
    rw [←sum_add_distrib,mul_sum]
    exact sum_le_sum fun k hk => row_split m v w e eq k (ne_of_mem_erase hk)
  have hK : K^2 = gradientConstant := Real.sq_sqrt hg
  have h : (a + K*(b+d))^2 ≤ 3*a^2+3*gradientConstant*b^2+3*gradientConstant*d^2 := by
    rw [← hK]
    linarith only [sq_nonneg (a-K*b),sq_nonneg (a-K*d),sq_nonneg (K*b-K*d)]
  apply le_of_mul_le_mul_left _ (pow_pos hN 4)
  linarith only [(pow_le_pow_left₀ (by positivity) ht 2).trans h,ha,
    mul_le_mul_of_nonneg_left hb hg, mul_le_mul_of_nonneg_left hd hg]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.second_parseval
#print axioms XuGap.MagneticGrid.row_split
#print axioms XuGap.MagneticGrid.row_zero
#print axioms XuGap.MagneticGrid.point_estimate
#print axioms XuGap.MagneticGrid.weighted_sum_sq
