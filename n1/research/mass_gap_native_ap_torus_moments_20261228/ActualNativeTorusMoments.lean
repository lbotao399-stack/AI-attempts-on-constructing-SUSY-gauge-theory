import XuGap.ActualNativeSmoothBandMoments
import Mathlib.Analysis.Fourier.AddCircleMulti
namespace XuGap.ActualNativeTorusMoments
noncomputable section
open Filter Topology
open scoped BigOperators
open UnitAddTorus
open XuGap.ActualNativeFourierMoments XuGap.NativeSmoothBandOrigin947 XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeSmoothBandRealDenom947 XuGap.NativeOverlapGradientSymbol947 XuGap.MagneticSpin947

def axisCircle (i:Fin 4) (t:ℝ):UnitAddTorus (Fin 4):=
  fun j=>if j=i then ((t/(2*Real.pi):ℝ):UnitAddCircle) else 0

theorem mFourier_axis (n:Fin 4→ℤ) (i:Fin 4) (t:ℝ):
    mFourier n (axisCircle i t)=Complex.exp (Complex.I*((t*(n i:ℝ):ℝ):ℂ)) := by
  change (∏ j:Fin 4, fourier (n j) (axisCircle i t j))=_
  rw [Finset.prod_eq_single i]
  · have hx : axisCircle i t i=((t/(2*Real.pi):ℝ):UnitAddCircle):=by simp [axisCircle]
    rw [hx,fourier_coe_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n i:ℂ)*((t/(2*Real.pi):ℝ):ℂ)/(1:ℂ))=_
    congr 1
    push_cast
    have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  · intro j hj hji
    simp [axisCircle,hji,fourier_eval_zero]
  · simp

/-- Actual pointwise 4-torus inverse Fourier series on the physical
momentum line; use the original Haar coefficient, not a fitted series. -/
theorem torus_symbolLine (f:C(UnitAddTorus (Fin 4),ℂ))
    (h0:Summable (fun n:Fin 4→ℤ=>‖mFourierCoeff f n‖))
    (i:Fin 4) (t:ℝ):
    f (axisCircle i t)=symbolLine (mFourierCoeff f) (fun n=>(n i:ℝ)) t := by
  have hh:=hasSum_mFourier_series_apply_of_summable (Summable.of_norm h0) (axisCircle i t)
  rw [symbolLine]
  symm
  convert hh.tsum_eq using 1
  congr 1
  funext n
  rw [mFourier_axis,smul_eq_mul,smul_eq_mul,mul_comm]

/-- A local equality at zero suffices for the moment identities.
No periodicity of the centered real chart formula outside the
centered cube is assumed. -/
theorem local_moments_of_direction {L V P:Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K:L→V) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j) * ‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖))
    (φ:P→V) (D:P→L[ℝ]V) (p:P) (a:V)
    (heq:(fun t:ℝ=>φ (t • p))=ᶠ[𝓝 0] symbolLine K r) (hz:φ 0=0)
    (hD:HasFDerivAt φ D 0) (ha:D p=Complex.I • a) :
    (∑' j:L,K j)=0 ∧ (∑' j:L,(r j:ℂ) • K j)=a := by
  have hline : HasDerivAt (fun t:ℝ=>t • p) p 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have hD' : HasFDerivAt φ D ((fun t:ℝ=>t • p) 0) := by simpa using hD
  have hh:=hD'.comp_hasDerivAt (0:ℝ) hline
  have hf : HasDerivAt (fun t:ℝ=>φ (t • p)) (Complex.I • a) 0 := by
    simpa [Function.comp_def,ha] using hh
  have hz' : symbolLine K r 0=0 := by
    rw [←heq.eq_of_nhds]
    simpa using hz
  have hm:=moments_of_symbol K r h0 h1 h2 (symbolLine K r) (Complex.I • a)
    rfl hz' (hf.congr_of_eventuallyEq heq.symm)
  exact ⟨hm.1,raw_first_moment K r h1 a hm.2⟩

/-- The actual componentwise native smooth Band Haar coefficient has
zero zeroth moment and the gamma half-slope in one physical axis.
Only its true continuous periodic extension and summable moments
remain as explicit source-bound hypotheses. -/
theorem actual_band_Haar_moments (k:ℕ) (v:Spin) (i j:Fin 4)
    (f:C(UnitAddTorus (Fin 4),ℂ))
    (h0:Summable (fun n:Fin 4→ℤ=>‖mFourierCoeff f n‖))
    (h1:Summable (fun n:Fin 4→ℤ=>abs (n i:ℝ)*‖mFourierCoeff f n‖))
    (h2:Summable (fun n:Fin 4→ℤ=>(n i:ℝ)^2*‖mFourierCoeff f n‖))
    (heq:(fun t:ℝ=>smoothBandOperator k (t • (Pi.single i 1:Momentum)) v j)
      =ᶠ[𝓝 0] (fun t=>f (axisCircle i t))) :
    (∑' n:Fin 4→ℤ,mFourierCoeff f n)=0 ∧
      (∑' n:Fin 4→ℤ,(n i:ℂ) • mFourierCoeff f n)=
        ((1/2:ℂ) • realSlash (Pi.single i 1:Momentum) v) j := by
  let P:Spin→L[ℝ]ℂ:=(PiLp.proj (𝕜:=ℂ) 2 (fun _:Fin 4=>ℂ) j).restrictScalars ℝ
  let D:=fderiv ℝ (fun q:Momentum=>smoothBandOperator k q v) 0
  have hD : HasFDerivAt (fun q:Momentum=>smoothBandOperator k q v) D 0:=
    (smoothBand_origin_deriv k v).differentiableAt.hasFDerivAt
  have hh := P.hasFDerivAt.comp 0 hD
  have he:(fun t:ℝ=>smoothBandOperator k (t • (Pi.single i 1:Momentum)) v j)=ᶠ[𝓝 0]
    symbolLine (mFourierCoeff f) (fun n=>(n i:ℝ)) := by
    filter_upwards [heq] with t ht
    exact ht.trans (torus_symbolLine f h0 i t)
  apply local_moments_of_direction (mFourierCoeff f) (fun n=>(n i:ℝ)) h0 h1 h2
    (fun q:Momentum=>smoothBandOperator k q v j) (P.comp D) (Pi.single i 1:Momentum) _ he
  · simp [smoothBandOperator]
  · exact hh
  · change D (Pi.single i 1:Momentum) j=Complex.I • _
    rw [smoothBand_origin_slope]
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring

#print axioms XuGap.ActualNativeTorusMoments.mFourier_axis
#print axioms XuGap.ActualNativeTorusMoments.torus_symbolLine
#print axioms XuGap.ActualNativeTorusMoments.local_moments_of_direction
#print axioms XuGap.ActualNativeTorusMoments.actual_band_Haar_moments
end
end XuGap.ActualNativeTorusMoments
