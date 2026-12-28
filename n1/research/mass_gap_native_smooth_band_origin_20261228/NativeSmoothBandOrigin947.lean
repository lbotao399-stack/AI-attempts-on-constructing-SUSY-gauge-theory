import XuGap.NativeSmoothBandFilled947
namespace XuGap.NativeSmoothBandOrigin947
noncomputable section
open scoped BigOperators
open Real Finset Filter Metric Topology
open XuGap.NativeSmoothBandFilled947 XuGap.NativeSmoothBandNonprincipal947 XuGap.NativeSmoothBandPrincipal947
open XuGap.NativeSmoothBandRegular947 XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeActualSmoothBand947 XuGap.MagneticSpin947 XuGap.NativeOverlapGradientSymbol947

theorem principalDen_contDiff (k:ℕ) (n:ℕ∞):ContDiff ℝ n (principalDen k):=
  contDiff_const.mul (((wilsonOmega_contDiff n).add (wilsonW_contDiff n)).comp (aliasArg_contDiff (2*k+1) 0 n))

theorem scaledSine_contDiff (k:ℕ) (n:ℕ∞):ContDiff ℝ n (scaledSine k):=by
  rw [contDiff_pi]
  intro i
  exact contDiff_const.mul (Real.contDiff_sin.comp (aliasArg_component_contDiff (2*k+1) 0 i n))

theorem regularScalar_contDiffAt (k:ℕ) (n:ℕ∞) : ContDiffAt ℝ n (regularScalar k) 0:=by
  have hu:=nonprincipalVector_contDiffAt k n
  have huc (i:Fin 4):ContDiffAt ℝ n (fun p=>nonprincipalVector k p i) 0:=
    ((ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).contDiff.contDiffAt).comp 0 hu
  have hd (i:Fin 4):ContDiffAt ℝ n (fun p=>scaledSine k p i) 0:=
    (contDiff_pi.mp (scaledSine_contDiff k n) i).contDiffAt
  have hsize:ContDiffAt ℝ n (fun p=>realGraphSize (nonprincipalVector k p)) 0:=by
    unfold realGraphSize
    exact ContDiffAt.sum (fun (i:Fin 4) _=>(huc i).pow 2)
  have hdot:ContDiffAt ℝ n (fun p=>dotProd (scaledSine k p) (nonprincipalVector k p)) 0:=by
    unfold dotProd
    exact ContDiffAt.sum (fun (i:Fin 4) _=>(hd i).mul (huc i))
  have hD:ContDiffAt ℝ n (principalDen k) 0:=(principalDen_contDiff k n).contDiffAt
  have hA:ContDiffAt ℝ n (principalAmp k) 0:=(principalAmp_contDiff k n).contDiffAt
  have hB:ContDiffAt ℝ n (principalOther k) 0:=(principalOther_contDiff k n).contDiffAt
  unfold regularScalar
  exact ((hD.mul (contDiffAt_const.add hsize)).add ((contDiffAt_const.mul hA).mul hdot)).add ((hA.pow 2).mul hB)

/-- Exact actual smooth filled band origin slope (i gamma/2)
for every odd occupancy width, in the original normalized field units. -/
theorem smoothBand_origin_deriv (k:ℕ) (v:Spin):
    HasFDerivAt (fun p:Momentum=>smoothBandOperator k p v)
      ((1/2:ℝ)•spinI.comp (slashOn v)) 0 := by
  let z := fun p:Momentum=>principalDen k p • v+spinI (slashOn v (regularVector k p))
  have hz0:z 0=0:=by simp [z,principalDen_value,regularVector_zero]
  have hD:= (principalDen_deriv k).smul (hasFDerivAt_const (c:=v) (x:=(0:Momentum)))
  have hR:=((spinI.comp (slashOn v)).hasFDerivAt.comp (0:Momentum) (regularVector_deriv k))
  have hz : HasFDerivAt z (spinI.comp (slashOn v)) 0:=by
    have hh:=hD.add hR
    convert hh using 1
    ext p i
    simp [principalDen_value,spinI]
  have hS:=((regularScalar_contDiffAt k 1).differentiableAt (by norm_num)).hasFDerivAt
  have hi:=(((regularScalar_contDiffAt k 1).differentiableAt (by norm_num)).inv (by rw [regularScalar_zero]; norm_num)).hasFDerivAt
  have hf : HasFDerivAt (filledGraphApply k v) ((1/2:ℝ)•spinI.comp (slashOn v)) 0:=by
    have hh:=hi.smul hz
    convert hh using 1
    ext p i
    simp [hz0,regularScalar_zero]
  have heq : (fun p:Momentum=>smoothBandOperator k p v)=ᶠ[𝓝 (0:Momentum)] filledGraphApply k v := by
    filter_upwards [Metric.ball_mem_nhds (0:Momentum) Real.pi_pos] with p hp
    apply (filledGraphApply_eq k v p _).symm
    intro i
    have hb:‖p‖<Real.pi:=by simpa [Metric.mem_ball,dist_zero_right] using hp
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).mp le_rfl i).trans (le_of_lt hb)
  exact hf.congr_of_eventuallyEq heq

theorem smoothBand_origin_slope (k:ℕ) (v:Spin) (p:Momentum) :
    fderiv ℝ (fun q:Momentum=>smoothBandOperator k q v) 0 p =
      (Complex.I/2) • realSlash p v := by
  rw [(smoothBand_origin_deriv k v).fderiv]
  change (1/2:ℝ) • (Complex.I • slashOn v p)=_
  rw [slashOn_apply]
  change (((1/2:ℝ):ℂ)) • (Complex.I • realSlash p v)=_
  rw [smul_smul]
  congr 1
  push_cast
  ring

end
end XuGap.NativeSmoothBandOrigin947
#print axioms XuGap.NativeSmoothBandOrigin947.principalDen_contDiff
#print axioms XuGap.NativeSmoothBandOrigin947.scaledSine_contDiff
#print axioms XuGap.NativeSmoothBandOrigin947.regularScalar_contDiffAt
#print axioms XuGap.NativeSmoothBandOrigin947.smoothBand_origin_deriv
#print axioms XuGap.NativeSmoothBandOrigin947.smoothBand_origin_slope
