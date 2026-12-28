import XuGap.ActualNativeBandKernel
namespace XuGap.ActualNativeBandOperatorMoments
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.ActualNativeBandHaar XuGap.ActualNativeBandCoefficient
open XuGap.ActualNativeBandKernel XuGap.ActualNativeHaarWeights
open XuGap.NativeSmoothBandSpin947 XuGap.NativeOverlapGradientSymbol947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeActualSmoothBand947

def entryCLM (i j:Fin 4):(Spin→L[ℂ]Spin)→L[ℂ]ℂ:=
  (EuclideanSpace.proj i:Spin→L[ℂ]ℂ).comp (ContinuousLinearMap.apply ℂ Spin (basisSpin j))

theorem entryCLM_apply (i j:Fin 4) (T:Spin→L[ℂ]Spin):entryCLM i j T=T (basisSpin j) i:=rfl

theorem operator_ext (S T:Spin→L[ℂ]Spin) (h:∀ i j,entryCLM i j S=entryCLM i j T):S=T:=by
  have he:∀ j:Fin 4,S (basisSpin j)=T (basisSpin j):=by
    intro j
    apply PiLp.ext
    intro i
    exact h i j
  have hb:(S:Spin→ₗ[ℂ]Spin)=(T:Spin→ₗ[ℂ]Spin):=by
    apply Basis.ext (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
    intro i
    simpa [basisSpin] using he i
  ext v i
  exact congrArg (fun A:Spin→ₗ[ℂ]Spin=>A v i) hb

theorem KOp_summable (k:ℕ):Summable (fun n:Index=>‖KOp k n‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (KOp_norm k)
    (summable_sum fun i _=>summable_sum fun j _=>
      (K_moments_summable k i j 0).1)

theorem KOp_first_summable (k:ℕ) (a:Fin 4):
    Summable (fun n:Index=>|(n a:ℝ)| * ‖KOp k n‖):=by
  have hh:Summable (fun n:Index=>∑ i:Fin 4,∑ j:Fin 4,|(n a:ℝ)| * ‖K k i j n‖):=
    summable_sum fun i _=>summable_sum fun j _=>(K_moments_summable k i j a).2.1
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n=>?_) hh
  simp_rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (KOp_norm k n) (abs_nonneg _)

theorem KOp_zero (k:ℕ):(∑' n:Index,KOp k n)=0:=by
  apply operator_ext
  intro i j
  have h:HasSum (fun n:Index=>K k i j n) (entryCLM i j (∑' n:Index,KOp k n)):=by
    convert (entryCLM i j).hasSum (Summable.of_norm (KOp_summable k)).hasSum using 1
    funext n
    rw [entryCLM_apply,KOp_basis_entry]
  rw [←h.tsum_eq,map_zero]
  exact (actual_K_moments k i j 0).1

theorem KOp_first (k:ℕ) (a:Fin 4):
    (∑' n:Index,(n a:ℂ) • KOp k n)=(1/2:ℂ) • realSlash (Pi.single a 1:Momentum):=by
  have hs:Summable (fun n:Index=>(n a:ℂ) • KOp k n):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) (KOp_first_summable k a)
    simpa only [Complex.norm_intCast,Int.cast_abs] using norm_smul_le (n a:ℂ) (KOp k n)
  apply operator_ext
  intro i j
  have h:HasSum (fun n:Index=>(n a:ℂ) • K k i j n)
      (entryCLM i j (∑' n:Index,(n a:ℂ) • KOp k n)):=by
    convert (entryCLM i j).hasSum hs.hasSum using 1
    funext n
    rw [map_smul,entryCLM_apply,KOp_basis_entry]
  rw [←h.tsum_eq,entryCLM_apply,ContinuousLinearMap.smul_apply]
  exact (actual_K_moments k i j a).2

#print axioms XuGap.ActualNativeBandOperatorMoments.entryCLM_apply
#print axioms XuGap.ActualNativeBandOperatorMoments.operator_ext
#print axioms XuGap.ActualNativeBandOperatorMoments.KOp_summable
#print axioms XuGap.ActualNativeBandOperatorMoments.KOp_first_summable
#print axioms XuGap.ActualNativeBandOperatorMoments.KOp_zero
#print axioms XuGap.ActualNativeBandOperatorMoments.KOp_first
end
end XuGap.ActualNativeBandOperatorMoments
