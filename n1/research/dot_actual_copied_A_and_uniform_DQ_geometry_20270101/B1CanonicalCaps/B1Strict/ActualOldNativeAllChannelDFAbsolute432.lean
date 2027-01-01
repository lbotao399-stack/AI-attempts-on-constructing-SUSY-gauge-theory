import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldNativeCurvatureJetDeltaRebound432

/-! The original actual copied fundamental face derivative has
a literal four-stored-link price. Negative signed-column pulls
use actual adjoint matrix entries of norm at most one, not an
arbitrary signed factor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeCurvatureJetAbs432(U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3):
    |actualNativeCurvatureJet U x μ ν e c c'|≤4:=by
  have hX:∀l,‖oneStoredColor e c l‖≤(1:ℝ):=by
    intro l
    by_cases he:l=e <;> simp [oneStoredColor,he,physicalColorBasisNorm]
  have hp:=actualPathJetPrice U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1 1 (by norm_num) hX
  have hC:=actualOldColorCoeffNorm432 (pathJet U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1) c'
  unfold actualNativeCurvatureJet
  exact hC.trans (by simpa [nativeSelectedFaceRoute] using hp)

theorem actualOldNativeAdjColorAbs432(u:SU2)(i j:Fin 3):|adjColor u i j|≤1:=by
  rw [adjColor_eq_colorCoeff]
  have h:=actualOldColorCoeffNorm432 (fundamental u*colorBasis j*star (fundamental u)) i
  refine h.trans ?_
  calc
    _≤‖fundamental u*colorBasis j‖*‖star (fundamental u)‖:=norm_mul_le _ _
    _≤(‖fundamental u‖*‖colorBasis j‖)*‖star (fundamental u)‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _=_:=by rw [←fund_inv,fund_norm_one,fund_norm_one,physicalColorBasisNorm];norm_num

theorem actualOldNativeSignedPullAbs432(U:Config n)(h:ActualOldNativeAffineChannel432)
    (D:Link n×Fin 3→ℝ)(B:ℝ)(hB:0≤B)(hD:∀q,|D q|≤B)(q:Link n×Fin 3):
    |actualOldNativeAffinePhysicalColumn432 U h D q|≤3*B:=by
  unfold actualOldNativeAffinePhysicalColumn432
  dsimp only
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑d:Fin 3,B:=by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      have hc:|(if h.2 (actualOldNativeAffineSignedStoredInv432 h q.1).2 then
          (if d=q.2 then (1:ℝ) else 0) else -adjColor ((U q.1)⁻¹) d q.2)|≤1:=by
        split
        · split <;> norm_num
        · simpa using actualOldNativeAdjColorAbs432 ((U q.1)⁻¹) d q.2
      exact (mul_le_mul hc (hD _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    _=_:=by simp

theorem actualOldNativeAllChannelPhysicalDFAbs432 {N M:ℕ+}[NeZero N.val]
    {step:ActualOrdinaryHistoryStep}(V:Config M.val)(h:ActualOldNativeAffineChannel432)
    (f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    |actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q|≤12:=by
  exact (actualOldNativeSignedPullAbs432 _ h _ 4 (by norm_num)
    (fun q=>actualOldNativeCurvatureJetAbs432 _ _ _ _ q.1 q.2 c) q).trans_eq (by norm_num)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureJetAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelPhysicalDFAbs432
