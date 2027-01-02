import ActualPortPackedScalarKernelCong432
/-! Scalar combine for the two exact named packed heat identities,
keeping complex normalization parenthesis outside dependent CFC terms. -/
namespace Paper
noncomputable section
theorem actualPortPackedNamedHeatCombine432 {X z t:ℂ}{a w v:ℝ}
    (h:X=(((a*w:ℝ):ℂ)*z))(g:(w:ℂ)*z=(v:ℂ)*t):
    X=(((a*v:ℝ):ℂ)*t):=by
  rw [h,actualPortPackedScalarAssoc432 a w z,g,←actualPortPackedScalarAssoc432 a v t]
end
end Paper
#print axioms Paper.actualPortPackedNamedHeatCombine432
