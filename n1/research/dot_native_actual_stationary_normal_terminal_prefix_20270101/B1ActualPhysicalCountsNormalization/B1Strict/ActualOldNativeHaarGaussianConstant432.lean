import ActualOldNativePauliHaarCoordinate432
/-! Literal November (11.3) s_g for actual three-color SU2,
with exact normalized Pauli j(0), one original g=1/sqrt y.
Source scalar; actual Haar change of variables separate. -/
namespace Step17Source.Occupied.Marked
noncomputable section
def actualOldNativeHaarGaussianConstant432(y:ℝ):ℝ:=
    (2*Real.pi*((Real.sqrt y)⁻¹)^2)^((3:ℝ)/2)*actualOldNativePauliDensity432 0
theorem actualOldNativeHaarGaussianConstantExact432(y:ℝ):
    actualOldNativeHaarGaussianConstant432 y=
      (2*Real.pi*((Real.sqrt y)⁻¹)^2)^((3:ℝ)/2)/(2*Real.pi^2):=by
  unfold actualOldNativeHaarGaussianConstant432
  rw [actualOldNativePauliDensityAtZero432]
  ring
theorem actualOldNativeHaarGaussianConstantPos432(y:ℝ)(hy:0<y):
    0<actualOldNativeHaarGaussianConstant432 y:=by
  rw [actualOldNativeHaarGaussianConstantExact432]
  positivity
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianConstantExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianConstantPos432
