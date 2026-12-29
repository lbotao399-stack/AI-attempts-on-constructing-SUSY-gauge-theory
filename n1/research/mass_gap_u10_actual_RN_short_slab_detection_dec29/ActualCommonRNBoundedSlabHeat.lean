import XuGap.ActualCommonRNBoundedSlabShort
noncomputable section
open Set MeasureTheory Filter Topology
namespace XuGap

def actualPhysicalHeatSymbol (t:ℝ) (p:FourMomentum):ℂ:=
  (Real.exp (-t*max p.1 0):ℝ)

theorem actualPhysicalHeat_bounded (t:ℝ) (ht:0≤t):BoundedSymbol (actualPhysicalHeatSymbol t):=
  ⟨by unfold actualPhysicalHeatSymbol; fun_prop,1,fun p=>by
    unfold actualPhysicalHeatSymbol
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _))⟩

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

/-- The exact original energy projection contracts any original heat
evolution with a nonnegative time, using the same S.read. -/
theorem actualPhysicalHeat_cut (t:ℝ) (ht:0≤t):
    S.cut 0*S.read (actualPhysicalHeatSymbol t)=S.cut 0:=by
  unfold JointSpectrum.cut
  rw [←S.mul (energySymbol_bounded 0) (actualPhysicalHeat_bounded t ht)]
  congr 1
  funext p
  by_cases h:p.1≤0
  · simp [energySymbol,actualPhysicalHeatSymbol,h,max_eq_right h]
  · simp [energySymbol,h]

theorem actualPhysicalHeat_cut_norm (t:ℝ) (ht:0≤t) (v:H):
    ‖S.cut 0 v‖≤‖S.read (actualPhysicalHeatSymbol t) v‖:=by
  have h:=congrArg (fun A:H→L[ℂ]H=>A v) (actualPhysicalHeat_cut S t ht)
  change S.cut 0 (S.read (actualPhysicalHeatSymbol t) v)=S.cut 0 v at h
  rw [←h]
  exact ((S.cut 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band 0).contraction)

#print axioms XuGap.actualPhysicalHeat_bounded
#print axioms XuGap.actualPhysicalHeat_cut
#print axioms XuGap.actualPhysicalHeat_cut_norm
end XuGap
