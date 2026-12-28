import XuGap.ActualNativeBandHaar
import XuGap.ActualNativeHaarWeights
import XuGap.ActualNativeTorusMoments
namespace XuGap.ActualNativeBandCoefficient
noncomputable section
open Filter Topology UnitAddTorus
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeOverlapGradientSymbol947
open XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator
open XuGap.ActualNativeBandHaar XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeTorusLift XuGap.ActualNativeTorusMoments

/-- Actual coefficient, not a fit to a finite stencil. -/
def K (k:ℕ) (i j:Fin 4) (n:Index):ℂ:=mFourierCoeff (haarEntry k i j) n

theorem K_summable_weight (k:ℕ) (i j:Fin 4) (m:ℕ):
    Summable (fun n:Index=>(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)*‖K k i j n‖):=by
  exact actual_weighted_Haar_summable (haarEntry k i j) (globalWidth/4) (globalWidth/2)
    globalBound (by linarith [globalWidth_pos]) (haarEntry_decay k i j) m

theorem K_moments_summable (k:ℕ) (i j a:Fin 4):
    Summable (fun n:Index=>‖K k i j n‖) ∧
      Summable (fun n:Index=>|(n a:ℝ)| * ‖K k i j n‖) ∧
      Summable (fun n:Index=>(n a:ℝ)^2*‖K k i j n‖):=by
  have h:=K_summable_weight k i j 2
  have hL(n:Index):0≤ indexLength n:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hA(n:Index):|(n a:ℝ)|≤ indexLength n:=
    Finset.single_le_sum (f:=fun i:Fin 4=>|(n i:ℝ)|) (fun _ _=>abs_nonneg _) (Finset.mem_univ a)
  have hE(n:Index):1≤Real.exp ((globalWidth/4)*indexLength n):=
    Real.one_le_exp_iff.mpr (mul_nonneg (by linarith [globalWidth_pos]) (hL n))
  have hW(n:Index): (1+indexLength n)^2≤
      (1+indexLength n)^2*Real.exp ((globalWidth/4)*indexLength n):=by
    exact le_mul_of_one_le_right (sq_nonneg _) (hE n)
  refine ⟨Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) h,
    Summable.of_nonneg_of_le (fun _=>mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n=>?_) h,
    Summable.of_nonneg_of_le (fun _=>mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun n=>?_) h⟩
  · have h0:1≤ (1+indexLength n)^2:=by nlinarith [hL n]
    exact (by simpa using mul_le_mul_of_nonneg_right (h0.trans (hW n)) (norm_nonneg (K k i j n)))
  · have h0:|(n a:ℝ)|≤ (1+indexLength n)^2:=by linarith [hA n,show indexLength n≤ (1+indexLength n)^2 by nlinarith [hL n]]
    exact mul_le_mul_of_nonneg_right (h0.trans (hW n)) (norm_nonneg _)
  · have h0:(n a:ℝ)^2≤ (1+indexLength n)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith [hL n]:0≤1+indexLength n)];linarith [hA n])
    exact mul_le_mul_of_nonneg_right (h0.trans (hW n)) (norm_nonneg _)

theorem actual_axis_eventual (k:ℕ) (i j a:Fin 4):
    (fun t:ℝ=>smoothBandOperator k (t • (Pi.single a 1:Momentum)) (basisSpin j) i)
      =ᶠ[𝓝 0] (fun t=>haarEntry k i j (axisCircle a t)):=by
  have hsmall:∀ᶠ t:ℝ in 𝓝 0,|t|<Real.pi:=
    continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [hsmall] with t ht
  let p:Momentum:=t • (Pi.single a 1:Momentum)
  have hp:∀ l,|p l|≤Real.pi:=by
    intro l
    by_cases h:l=a
    · subst l;simpa [p,Pi.single_apply] using ht.le
    · simp [p,Pi.single_apply,h,Real.pi_pos.le]
  have haxis:ActualNativeTorusLift.circleMap (fun l=>p l/(2*Real.pi))=axisCircle a t:=by
    funext l
    by_cases h:l=a
    · subst l;simp [ActualNativeTorusLift.circleMap,axisCircle,p,Pi.single_apply]
    · simp [ActualNativeTorusLift.circleMap,axisCircle,p,Pi.single_apply,h]
  have hh:=haarEntry_real k i j p hp
  rw [haxis] at hh
  exact hh.symm

/-- Actual unit-width-normalized Band spin kernel has zero sum and
the actual native gamma half-slope in each coordinate. -/
theorem actual_K_moments (k:ℕ) (i j a:Fin 4):
    (∑' n:Index,K k i j n)=0 ∧
      (∑' n:Index,(n a:ℂ) • K k i j n)=
        ((1/2:ℂ) • realSlash (Pi.single a 1:Momentum) (basisSpin j)) i:=by
  obtain ⟨h0,h1,h2⟩:=K_moments_summable k i j a
  exact actual_band_Haar_moments k (basisSpin j) a i (haarEntry k i j) h0 h1 h2 (actual_axis_eventual k i j a)

#print axioms XuGap.ActualNativeBandCoefficient.K_summable_weight
#print axioms XuGap.ActualNativeBandCoefficient.K_moments_summable
#print axioms XuGap.ActualNativeBandCoefficient.actual_axis_eventual
#print axioms XuGap.ActualNativeBandCoefficient.actual_K_moments
end
end XuGap.ActualNativeBandCoefficient
