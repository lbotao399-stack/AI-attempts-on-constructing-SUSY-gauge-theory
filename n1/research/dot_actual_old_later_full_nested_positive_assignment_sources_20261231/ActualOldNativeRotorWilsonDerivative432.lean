import ActualOldNativeSignedShiftDerivative432
import ActualOldGroupedRotorBlocksSmooth432
import ActualOldGroupedHTailGlobalPrice432

/-! Exact actual old native global H/T and finite remainder
rotor derivative bounds. Only the selected positive direction
can contribute; backward adjoint follows the SAME derivative.
Fixed physical iPauli rotor, physical −1/2 is later. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
  XuGap.ActualU1MatrixSpectralU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldNativeStarRealCLM432:Op n→L[ℝ]Op n:=
  LinearMap.toContinuousLinearMap {
    toFun A:=star A
    map_add' A B:=star_add A B
    map_smul' r A:=by simp [star_smul]
  }

def actualOldRotorLapVelocity432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):Op n:=
  -(1/2:ℂ) • (actualOldRotorShiftVelocity432 U e c μ τ+
    star (actualOldRotorShiftVelocity432 U e c μ τ))

def actualOldRotorDiffVelocity432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):Op n:=
  (1/2:ℂ) • (actualOldRotorShiftVelocity432 U e c μ τ-
    star (actualOldRotorShiftVelocity432 U e c μ τ))

theorem actualOldRotorLap_hasDerivAt432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>wilsonLap ((colorRotation e c).flow.move t U) μ)
      (actualOldRotorLapVelocity432 U e c μ τ) τ:=by
  have hS:=actualOldRotorShift_hasDerivAt432 U e c μ τ
  have hA:HasDerivAt (fun t:ℝ=>star (shift ((colorRotation e c).flow.move t U) μ))
      (star (actualOldRotorShiftVelocity432 U e c μ τ)) τ:=
    (actualOldNativeStarRealCLM432 (n:=n)).hasFDerivAt.comp_hasDerivAt τ hS
  unfold wilsonLap actualOldRotorLapVelocity432
  simpa [←neg_smul] using (hasDerivAt_const τ (1:Op n)).sub ((hS.add hA).const_smul (1/2:ℂ))

theorem actualOldRotorDiff_hasDerivAt432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>wilsonDiff ((colorRotation e c).flow.move t U) μ)
      (actualOldRotorDiffVelocity432 U e c μ τ) τ:=by
  have hS:=actualOldRotorShift_hasDerivAt432 U e c μ τ
  have hA:HasDerivAt (fun t:ℝ=>star (shift ((colorRotation e c).flow.move t U) μ))
      (star (actualOldRotorShiftVelocity432 U e c μ τ)) τ:=
    (actualOldNativeStarRealCLM432 (n:=n)).hasFDerivAt.comp_hasDerivAt τ hS
  exact (hS.sub hA).const_smul _

def actualOldRotorHVelocity432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):Op n:=
  chir*∑μ:Fin 4,actualOldRotorLapVelocity432 U e c μ τ+
    liftSpin (gammaSpin μ)*actualOldRotorDiffVelocity432 U e c μ τ

theorem actualOldRotorH_hasDerivAt432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>wilsonH ((colorRotation e c).flow.move t U))
      (actualOldRotorHVelocity432 U e c τ) τ:=by
  have hμ:=fun μ=>(actualOldRotorLap_hasDerivAt432 U e c μ τ).add
    ((actualOldRotorDiff_hasDerivAt432 U e c μ τ).const_mul (liftSpin (gammaSpin μ)))
  have hSum:=HasDerivAt.sum (u:=Finset.univ) (fun μ _=>hμ μ)
  unfold wilsonH wilsonX actualOldRotorHVelocity432
  simpa using ((hasDerivAt_const τ (-(1:Op n))).add hSum).const_mul (chir:Op n)

theorem actualOldRotorHVelocity_norm432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):
    ‖actualOldRotorHVelocity432 U e c τ‖≤4:=by
  let W:=actualWilsonFrame U
  have hChir:‖(chir:Op n)‖=1:=unitary_norm _ (by rw [show (chir:Op n)=W.chir from rfl,W.chirSA,W.chirSq])
  unfold actualOldRotorHVelocity432
  rw [Finset.sum_eq_single e.2]
  · have hLap:‖actualOldRotorLapVelocity432 U e c e.2 τ‖≤2:=by
      unfold actualOldRotorLapVelocity432
      rw [norm_smul,show ‖-(1/2:ℂ)‖=1/2 by norm_num]
      linarith [norm_add_le (actualOldRotorShiftVelocity432 U e c e.2 τ)
        (star (actualOldRotorShiftVelocity432 U e c e.2 τ)),
        actualOldRotorShiftVelocity_norm432 U e c e.2 τ,
        norm_star (actualOldRotorShiftVelocity432 U e c e.2 τ)]
    have hDiff:‖actualOldRotorDiffVelocity432 U e c e.2 τ‖≤2:=by
      unfold actualOldRotorDiffVelocity432
      rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
      linarith [norm_sub_le (actualOldRotorShiftVelocity432 U e c e.2 τ)
        (star (actualOldRotorShiftVelocity432 U e c e.2 τ)),
        actualOldRotorShiftVelocity_norm432 U e c e.2 τ,
        norm_star (actualOldRotorShiftVelocity432 U e c e.2 τ)]
    refine (norm_mul_le _ _).trans ?_
    rw [hChir,one_mul]
    have hg:‖liftSpin (n:=n) (gammaSpin e.2)‖=1:=W.gamma_norm e.2
    have hm:=norm_mul_le (liftSpin (n:=n) (gammaSpin e.2))
      (actualOldRotorDiffVelocity432 U e c e.2 τ)
    rw [hg,one_mul] at hm
    linarith [norm_add_le (actualOldRotorLapVelocity432 U e c e.2 τ)
      (liftSpin (gammaSpin e.2)*actualOldRotorDiffVelocity432 U e c e.2 τ)]
  · intro μ _ h
    simp [actualOldRotorLapVelocity432,actualOldRotorDiffVelocity432,
      actualOldRotorShiftVelocity_other432 U e c μ τ h]
  · simp

def actualOldRotorSlackVelocity432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):Op n:=
  -(1/256:ℂ) • (actualOldRotorHVelocity432 U e c τ*wilsonH ((colorRotation e c).flow.move τ U)+
    wilsonH ((colorRotation e c).flow.move τ U)*actualOldRotorHVelocity432 U e c τ)

theorem actualOldRotorSlack_hasDerivAt432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>slack (wilsonH ((colorRotation e c).flow.move t U)))
      (actualOldRotorSlackVelocity432 U e c τ) τ:=by
  have hH:=actualOldRotorH_hasDerivAt432 U e c τ
  unfold slack actualOldRotorSlackVelocity432
  rw [pow_two]
  simpa [←neg_smul] using (hasDerivAt_const τ (1:Op n)).sub ((hH.mul hH).const_smul (1/256:ℂ))

theorem actualOldRotorSlackVelocity_norm432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ):
    ‖actualOldRotorSlackVelocity432 U e c τ‖≤1:=by
  unfold actualOldRotorSlackVelocity432
  rw [norm_smul,show ‖-(1/256:ℂ)‖=1/256 by norm_num]
  have h1:=norm_mul_le (actualOldRotorHVelocity432 U e c τ) (wilsonH ((colorRotation e c).flow.move τ U))
  have h2:=norm_mul_le (wilsonH ((colorRotation e c).flow.move τ U)) (actualOldRotorHVelocity432 U e c τ)
  have hH:=actualOldWilsonH_globalNorm432 ((colorRotation e c).flow.move τ U)
  have hd:=actualOldRotorHVelocity_norm432 U e c τ
  have hm1:=h1.trans (mul_le_mul hd hH (norm_nonneg _) (by norm_num))
  have hm2:=h2.trans (mul_le_mul hH hd (norm_nonneg _) (by norm_num))
  linarith [norm_add_le (actualOldRotorHVelocity432 U e c τ*wilsonH ((colorRotation e c).flow.move τ U))
    (wilsonH ((colorRotation e c).flow.move τ U)*actualOldRotorHVelocity432 U e c τ)]

/-- Exact derivative of native complete T^r with one ordered
strike sum (real rotor). The all-real bound r·2^r is a
conservative uniform finite remainder price, not a
geometric substitute for the actual capped grouped T^k. -/
theorem actualOldRotorSlackPower_derivBound432(U:Config n)(e:Link n)(c:Fin 3)(τ:ℝ)(r:ℕ):
    ‖deriv (fun t:ℝ=>(slack (wilsonH ((colorRotation e c).flow.move t U)))^r) τ‖≤(r:ℝ)*2^r:=by
  let T:=fun t:ℝ=>slack (wilsonH ((colorRotation e c).flow.move t U))
  have hD:=actualOldRotorSlack_hasDerivAt432 U e c τ
  have hd:‖deriv T τ‖≤1:=by rw [hD.deriv];exact actualOldRotorSlackVelocity_norm432 U e c τ
  have ht:‖T τ‖≤2:=actualOldSlack_globalNorm432 _
  induction r with
  | zero=>simp
  | succ r ih=>
    have hf:DifferentiableAt ℝ (fun t:ℝ=>T t^r) τ:=hD.differentiableAt.pow r
    simp_rw [pow_succ]
    rw [deriv_mul hf hD.differentiableAt]
    have hA:‖deriv (fun t:ℝ=>T t^r) τ*T τ‖≤(r:ℝ)*2^r*2:=
      (norm_mul_le _ _).trans (mul_le_mul ih ht (norm_nonneg _) (by positivity))
    have hB:‖T τ^r*deriv T τ‖≤2^r:=
      (norm_mul_le _ _).trans
        ((mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ht r))
          hd (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    refine (norm_add_le _ _).trans ?_
    rw [Nat.cast_succ,pow_succ]
    linarith

end
end XuGap.ActualMicroscopicRowsU01
