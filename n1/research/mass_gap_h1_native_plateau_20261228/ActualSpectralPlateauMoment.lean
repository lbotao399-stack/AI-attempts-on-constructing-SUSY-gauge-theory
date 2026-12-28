import XuGap.ActualSpectralPowerCore
import XuGap.ActualSpectralPlateauField
noncomputable section
open Filter Topology
namespace XuGap
section ActualEnergyMoment
open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

def actualPlateauMoment (n : ℕ) (p : FourMomentum) : ℂ :=
  (max p.1 0:ℝ) * upperEnergyRamp n 0 p

theorem actualPlateauMoment_continuous (n : ℕ) : Continuous (actualPlateauMoment n) :=
  (Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).mul
    (upperEnergyRamp_continuous n 0)

theorem actualPlateauMoment_bound (n : ℕ) (p : FourMomentum) :
    ‖actualPlateauMoment n p‖ ≤ (n:ℝ)+1 := by
  by_cases h : p.1 ≤ (n:ℝ)+1
  · rw [actualPlateauMoment,norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_max_right _ _)]
    exact (mul_le_mul_of_nonneg_left (upperEnergyRamp_bounds n 0 p)
      (le_max_right _ _)).trans (by simpa using max_le h (by positivity : (0:ℝ) ≤ (n:ℝ)+1))
  · rw [actualPlateauMoment,upperEnergyRamp_zero n 0 p (by simpa using le_of_not_ge h),mul_zero,norm_zero]
    positivity

theorem actualPlateauMoment_bounded (n : ℕ) : BoundedSymbol (actualPlateauMoment n) :=
  ⟨(actualPlateauMoment_continuous n).measurable,(n:ℝ)+1,actualPlateauMoment_bound n⟩

theorem actualEnergyGenerator_plateau (n : ℕ) (x : T.resolution.smooth)
    (hx : T.cut n x = (x:H)) :
    (actualEnergyGenerator T x : H) = T.read (actualPlateauMoment n) x := by
  have hh : (actualEnergyGenerator T x:H) = T.HP n x := by
    have h := T.reduce (actualEnergyGenerator T) (fun e _ x => actualEnergyGenerator_cut T e x)
      n (Nat.cast_nonneg n) x
    rw [show (⟨T.cut n x,T.cut_smooth _ _⟩:T.resolution.smooth)=x from Subtype.ext hx] at h
    exact h.symm.trans (actualEnergyGenerator_cut T n x)
  rw [hh,← hx,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  change (T.read (fun p => (firstMoment n p:ℂ))*T.read (energySymbol n)) x =
    (T.read (actualPlateauMoment n)*T.read (energySymbol n)) x
  rw [← T.mul (firstMoment_bounded _) (energySymbol_bounded _),
    ← T.mul (actualPlateauMoment_bounded _) (energySymbol_bounded _)]
  congr 2
  funext p
  by_cases hp : p.1 ≤ (n:ℝ)
  · rw [actualPlateauMoment,upperEnergyRamp_one _ _ _ hp]
    simp [firstMoment,energySymbol,hp]
  · simp [energySymbol,hp]

#print axioms XuGap.actualPlateauMoment_continuous
#print axioms XuGap.actualPlateauMoment_bound
#print axioms XuGap.actualPlateauMoment_bounded
#print axioms XuGap.actualEnergyGenerator_plateau
end ActualEnergyMoment


end XuGap
