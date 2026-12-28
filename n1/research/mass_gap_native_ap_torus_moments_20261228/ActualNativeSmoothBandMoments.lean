import XuGap.ActualNativeFourierMoments
import XuGap.NativeSmoothBandOrigin947
namespace XuGap.ActualNativeFourierMoments
noncomputable section
open Filter Topology
variable {L V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem raw_first_moment (K:L→V) (r:L→ℝ)
    (h1:Summable (fun j:L=>abs (r j)*‖K j‖)) (a:V)
    (hd:firstMoment K r=Complex.I • a) :
    (∑' j:L,(r j:ℂ) • K j)=a := by
  have hR : Summable (fun j:L=>(r j:ℂ) • K j) := by
    apply Summable.of_norm
    apply h1.congr
    intro j
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  unfold firstMoment at hd
  have he : (∑' j:L,(Complex.I*(r j:ℂ)) • K j)=
      Complex.I • (∑' j:L,(r j:ℂ) • K j) := by
    rw [← hR.tsum_const_smul]
    congr 1
    funext j
    rw [smul_smul]
  rw [he] at hd
  have hh:=congrArg (fun z:V=> (-Complex.I) • z) hd
  simpa [smul_smul,Complex.I_mul_I] using hh

/-- The spectral-symbol derivative in a real coordinate direction
determines the genuine unweighted zeroth and raw displacement first
moments of the actual inverse Fourier series. -/
theorem moments_of_direction {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K:L→V) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j)*‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖))
    (φ:P→V) (D:P→L[ℝ]V) (p:P) (a:V)
    (heq:∀ t:ℝ, φ (t • p)=symbolLine K r t) (hz:φ 0=0)
    (hD:HasFDerivAt φ D 0) (ha:D p=Complex.I • a) :
      (∑' j:L,K j)=0 ∧ (∑' j:L,(r j:ℂ) • K j)=a := by
  have hline : HasDerivAt (fun t:ℝ=>t • p) p 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have hD' : HasFDerivAt φ D ((fun t:ℝ=>t • p) 0) := by simpa using hD
  have hh:=hD'.comp_hasDerivAt (0:ℝ) hline
  have hf : HasDerivAt (fun t:ℝ=>φ (t • p)) (Complex.I • a) 0 := by
    simpa [Function.comp_def,ha] using hh
  obtain ⟨hzero,hm⟩:=moments_of_symbol K r h0 h1 h2 (fun t:ℝ=>φ (t • p)) (Complex.I • a)
    (funext heq) (by simpa using hz) hf
  exact ⟨hzero,raw_first_moment K r h1 a hm⟩

#print axioms XuGap.ActualNativeFourierMoments.raw_first_moment
#print axioms XuGap.ActualNativeFourierMoments.moments_of_direction
end
end XuGap.ActualNativeFourierMoments

namespace XuGap.ActualNativeSmoothBandMoments
noncomputable section
open XuGap.NativeSmoothBandOrigin947 XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeOverlapGradientSymbol947 XuGap.MagneticSpin947
open XuGap.ActualNativeFourierMoments
variable {L:Type*}

/-- Bind the actual odd-width smooth Band symbol to its true inverse
Fourier coefficients on a coordinate line; Fourier inversion and
absolute moment bounds remain explicit hypotheses. -/
theorem band_moments (k:ℕ) (v:Spin) (p:Momentum) (K:L→Spin) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j)*‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖))
    (heq:∀ t:ℝ, smoothBandOperator k (t • p) v=symbolLine K r t) :
    (∑' j:L,K j)=0 ∧ (∑' j:L,(r j:ℂ) • K j)=(1/2:ℂ) • realSlash p v := by
  have hD:HasFDerivAt (fun q:Momentum=>smoothBandOperator k q v)
      (fderiv ℝ (fun q:Momentum=>smoothBandOperator k q v) 0) 0 :=
    (smoothBand_origin_deriv k v).differentiableAt.hasFDerivAt
  apply moments_of_direction K r h0 h1 h2 (fun q:Momentum=>smoothBandOperator k q v) _ p _ heq
  · simp [smoothBandOperator]
  · exact hD
  · rw [smoothBand_origin_slope,smul_smul]
    congr 1
    ring_nf

#print axioms XuGap.ActualNativeSmoothBandMoments.band_moments
end
end XuGap.ActualNativeSmoothBandMoments
