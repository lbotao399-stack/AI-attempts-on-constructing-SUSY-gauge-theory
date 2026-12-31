import ActualOldGroupedRotorBlockDerivativeBounds432
import ActualOldGroupedCutoffSmoothDerivative432

/-! True smooth radial HS derivative on actual 12-color/spin
block. Differentiate actual summed squared moduli by real
coordinates, then Cauchy-Schwarz. No derivative of unsquared
norm at zero, no derivative of the Borel sector flag. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section

def actualOldColorSpinEntryRealCLM432(i j:OldFermionFiber):OldColorSpinBlock→L[ℝ]ℂ:=
  LinearMap.toContinuousLinearMap {
    toFun B:=B i j
    map_add' A B:=rfl
    map_smul' r B:=rfl
  }

def actualOldHSsqVelocity432(B D:OldColorSpinBlock):ℝ:=
  2*∑ i:OldFermionFiber,∑j:OldFermionFiber,(star (B i j)*D i j).re

theorem actualOldHSsq_hasDerivAt432(B:ℝ→OldColorSpinBlock)(τ:ℝ)(D:OldColorSpinBlock)
    (hD:HasDerivAt B D τ):
    HasDerivAt (fun t=>actualOldBlockHSsq (B t)) (actualOldHSsqVelocity432 (B τ) D) τ:=by
  have hEntry:∀i j,HasDerivAt (fun t=>B t i j) (D i j) τ:=
    fun i j=>(actualOldColorSpinEntryRealCLM432 i j).hasFDerivAt.comp_hasDerivAt τ hD
  have hSq:∀i j,HasDerivAt (fun t=>‖B t i j‖^2) (2*(star (B τ i j)*D i j).re) τ:=by
    intro i j
    simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hEntry i j)
    have hi:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hEntry i j)
    convert (hr.mul hr).add (hi.mul hi) using 1
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  unfold actualOldBlockHSsq actualOldHSsqVelocity432
  convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>
    HasDerivAt.sum (u:=Finset.univ) (fun j _=>hSq i j)) using 1
  simp [Finset.mul_sum]

theorem actualOldHSsq_nonneg432(B:OldColorSpinBlock):0≤actualOldBlockHSsq B:=by
  unfold actualOldBlockHSsq
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _

theorem actualOldHSsqVelocity_bound432(B D:OldColorSpinBlock):
    |actualOldHSsqVelocity432 B D|≤
      2*Real.sqrt (actualOldBlockHSsq B)*Real.sqrt (actualOldBlockHSsq D):=by
  have h1:|∑i:OldFermionFiber,∑j:OldFermionFiber,(star (B i j)*D i j).re|≤
      ∑i:OldFermionFiber,∑j:OldFermionFiber,‖B i j‖*‖D i j‖:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star])
  have h2:(∑i:OldFermionFiber,∑j:OldFermionFiber,‖B i j‖*‖D i j‖)^2≤
      actualOldBlockHSsq B*actualOldBlockHSsq D:=by
    unfold actualOldBlockHSsq
    simp_rw [←Fintype.sum_prod_type]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p:OldFermionFiber×OldFermionFiber=>‖B p.1 p.2‖) (fun p=>‖D p.1 p.2‖)
  have h3:(∑i:OldFermionFiber,∑j:OldFermionFiber,‖B i j‖*‖D i j‖)≤
      Real.sqrt (actualOldBlockHSsq B)*Real.sqrt (actualOldBlockHSsq D):=by
    apply le_of_sq_le_sq
    · rw [mul_pow,Real.sq_sqrt (actualOldHSsq_nonneg432 B),
        Real.sq_sqrt (actualOldHSsq_nonneg432 D)]
      exact h2
    · positivity
  unfold actualOldHSsqVelocity432
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h3) (by norm_num)

/-- True original radial block derivative on arbitrary real
smooth block germ. This is only used for the actual T^k
native rotor germ below, not a new physical cutoff. -/
theorem actualOldGroupedCutoffBlock_derivBound432(k:ℕ)
    (B:ℝ→OldColorSpinBlock)(τ:ℝ)(D:OldColorSpinBlock)(hD:HasDerivAt B D τ)
    (M:ℝ)(hM:0≤M)(hχ:∀s:ℝ,|deriv (actualOldGroupedCutoff k) s|≤M):
    ‖deriv (fun t:ℝ=>(actualOldGroupedCutoff k (actualOldBlockHSsq (B t)):ℂ) • B t) τ‖≤
      (1+2*M*actualOldGroupedCutHi432 k)*Real.sqrt (actualOldBlockHSsq D):=by
  let s:=actualOldBlockHSsq (B τ)
  let ds:=actualOldHSsqVelocity432 (B τ) D
  let χ:=actualOldGroupedCutoff k
  have hs:HasDerivAt (fun t=>actualOldBlockHSsq (B t)) ds τ:=actualOldHSsq_hasDerivAt432 B τ D hD
  have hDiff:DifferentiableAt ℝ χ s:=
    (actualOldGroupedCutoff_contDiff432 k).differentiable (by simp) s
  have hScalar:HasDerivAt (fun t:ℝ=>(χ (actualOldBlockHSsq (B t)):ℂ))
      ((deriv χ s*ds:ℝ):ℂ) τ:=
    (hDiff.hasDerivAt.comp τ hs).ofReal_comp
  rw [(hScalar.smul hD).deriv]
  change ‖((deriv χ s*ds:ℝ):ℂ) • B τ+(χ s:ℂ) • D‖≤_
  refine (norm_add_le _ _).trans ?_
  have hFirst:‖((deriv χ s*ds:ℝ):ℂ) • B τ‖≤
      2*M*actualOldGroupedCutHi432 k*Real.sqrt (actualOldBlockHSsq D):=by
    by_cases h:s<actualOldGroupedCutLo432 k ∨ actualOldGroupedCutHi432 k<s
    · rw [show deriv χ s=0 from actualOldGroupedCutoff_derivOutside432 k s h]
      simp <;> positivity
    · have hHigh:s≤actualOldGroupedCutHi432 k:=by push_neg at h;exact h.2
      have hB:=actualOldColorSpinBlock_opNorm_le_HS432 (B τ)
      have hDs:=actualOldHSsqVelocity_bound432 (B τ) D
      have hBcap:‖B τ‖≤Real.sqrt (actualOldGroupedCutHi432 k):=hB.trans (Real.sqrt_le_sqrt hHigh)
      have hS:|ds|≤2*Real.sqrt (actualOldGroupedCutHi432 k)*Real.sqrt (actualOldBlockHSsq D):=by
        refine hDs.trans ?_
        gcongr
        exact Real.sqrt_le_sqrt hHigh
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      have hh:|deriv χ s|*|ds|*‖B τ‖≤
          M*(2*Real.sqrt (actualOldGroupedCutHi432 k)*Real.sqrt (actualOldBlockHSsq D))*
            Real.sqrt (actualOldGroupedCutHi432 k):=by gcongr
      refine hh.trans_eq ?_
      have h0:0≤actualOldGroupedCutHi432 k:=by unfold actualOldGroupedCutHi432;positivity
      calc
        _=2*M*(Real.sqrt (actualOldGroupedCutHi432 k))^2*Real.sqrt (actualOldBlockHSsq D):=by ring
        _=_:=by rw [Real.sq_sqrt h0]
  have hSecond:‖(χ s:ℂ) • D‖≤Real.sqrt (actualOldBlockHSsq D):=by
    obtain ⟨h0,h1,_⟩:=actualOldGroupedCutoff_range432 k s
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (actualOldColorSpinBlock_opNorm_le_HS432 D)
  linarith

variable {n:ℕ}[NeZero n]

/-- Actual original grouped physical rotor numerical derivative
constant of §2, on every real chart and all τ. M is a genuine
fixed derivative bound of the actual χ, not a new physical cap. -/
theorem actualOldGroupedRotorT_derivBound432(k:ℕ)(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ M:ℝ)(hM:0≤M)(hχ:∀s:ℝ,|deriv (actualOldGroupedCutoff k) s|≤M):
    ‖deriv (actualOldGroupedRotorT432 k U e c x y) τ‖≤
      actualOldGroupedRotorTCutDerivativeCap432 k M:=by
  let B:=actualOldGroupedRotorR432 k U e c x y
  have hd:DifferentiableAt ℝ B τ:=((actualOldGroupedRotorR_smooth432 k U e c x y).differentiable
    (by simp)) τ
  have h:=actualOldGroupedCutoffBlock_derivBound432 k B τ (deriv B τ) hd.hasDerivAt M hM hχ
  refine h.trans ?_
  unfold actualOldGroupedRotorTCutDerivativeCap432 actualOldGroupedCutHi432
  exact mul_le_mul_of_nonneg_left (actualOldGroupedRotorR_derivHS432 k U e c x y τ) (by positivity)

end
end XuGap.ActualMicroscopicRowsU01
