import ActualOldNativeRotorWilsonDerivative432
import ActualOldAdmittedRotorNeighborhood432

/-! Actual finite site block restriction of the native real
rotor derivative. Same physical 12 spin/color fiber, no
unbounded operator continuation. Entry restriction commutes
with the true real derivative by finite continuous linearity.
Source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldSiteBlockRealCLM432(x y:Site n):Op n→L[ℝ]OldColorSpinBlock:=
  LinearMap.toContinuousLinearMap {
    toFun A:=actualOldSiteBlock A x y
    map_add' A B:=rfl
    map_smul' r A:=rfl
  }

theorem actualOldGroupedRotorH_deriv432(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ:ℝ):
    deriv (actualOldGroupedRotorH432 U e c x y) τ=
      actualOldSiteBlock (actualOldRotorHVelocity432 U e c τ) x y:=by
  exact ((actualOldSiteBlockRealCLM432 x y).hasFDerivAt.comp_hasDerivAt τ
    (actualOldRotorH_hasDerivAt432 U e c τ)).deriv

theorem actualOldGroupedRotorR_deriv432(r:ℕ)(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ:ℝ):
    deriv (actualOldGroupedRotorR432 r U e c x y) τ=
      actualOldSiteBlock (deriv (fun t:ℝ=>(slack (wilsonH ((colorRotation e c).flow.move t U)))^r) τ) x y:=by
  have h:=((actualOldRotorSlack_smooth432 U e c).pow r).differentiable
    (by simp : (⊤:WithTop ℕ∞)≠0) τ
  exact ((actualOldSiteBlockRealCLM432 x y).hasFDerivAt.comp_hasDerivAt τ h.hasDerivAt).deriv

theorem actualOldGroupedRotorH_derivBound432(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ:ℝ):
    ‖deriv (actualOldGroupedRotorH432 U e c x y) τ‖≤48:=by
  rw [actualOldGroupedRotorH_deriv432]
  exact (actualOldNativeSiteBlockNorm432 _ _ _).trans
    (by linarith [actualOldRotorHVelocity_norm432 U e c τ])

theorem actualOldGroupedRotorR_derivBound432(r:ℕ)(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ:ℝ):
    ‖deriv (actualOldGroupedRotorR432 r U e c x y) τ‖≤12*(r:ℝ)*2^r:=by
  rw [actualOldGroupedRotorR_deriv432]
  exact (actualOldNativeSiteBlockNorm432 _ _ _).trans
    (by linarith [actualOldRotorSlackPower_derivBound432 U e c τ r])

/-- Actual full 12-column HS bound of derivative of the
genuine grouped remainder, stronger than the conservative
12× full operator bound; use it to price radial derivative
without mistaking op derivative for HS derivative. -/
theorem actualOldGroupedRotorR_derivHS432(r:ℕ)(U:Config n)(e:Link n)(c:Fin 3)
    (x y:Site n)(τ:ℝ):
    Real.sqrt (actualOldBlockHSsq (deriv (actualOldGroupedRotorR432 r U e c x y) τ))≤
      12*(r:ℝ)*2^r:=by
  rw [actualOldGroupedRotorR_deriv432]
  let A:=deriv (fun t:ℝ=>(slack (wilsonH ((colorRotation e c).flow.move t U)))^r) τ
  have hA:‖A‖≤(r:ℝ)*2^r:=actualOldRotorSlackPower_derivBound432 U e c τ r
  have hSq:actualOldBlockHSsq (actualOldSiteBlock A x y)≤(12*(r:ℝ)*2^r)^2:=by
    refine (actualOldNativeSiteBlockHS_cap432 A x y).trans ?_
    have hp:‖A‖^2≤((r:ℝ)*2^r)^2:=pow_le_pow_left₀ (norm_nonneg _) hA 2
    nlinarith [sq_nonneg ((r:ℝ)*2^r)]
  exact (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (by positivity))

end
end XuGap.ActualMicroscopicRowsU01
