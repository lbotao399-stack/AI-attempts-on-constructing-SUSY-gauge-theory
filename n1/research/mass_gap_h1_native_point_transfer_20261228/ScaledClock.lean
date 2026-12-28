import D4Bridge.RegularTensor
import XuGap.ActualFiniteBandUltralimitNativeTimeFamily

/-! On an original band the scaled plateau moment is exactly the scaled
Hamiltonian. This includes the zero band. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)

theorem plateau_left {E : ℝ} (hE : 0 < E) (l : ℕ) :
    S.read (auxSymbol (actualPlateauMoment l) E) * S.cut (E*l) =
      (↑E⁻¹ : ℂ) • S.HP (E*l) := by
  rw [JointSpectrum.cut,JointSpectrum.HP,
    ← S.mul (auxSymbol_bounded (actualPlateauMoment_bounded l) _) (energySymbol_bounded _),
    ← S.scale _ (firstMoment_bounded _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ E*l
  · have h : (E⁻¹ • p).1 ≤ (l:ℝ) := (inv_mul_le_iff₀ hE).mpr hp
    rw [auxSymbol,actualPlateauMoment,upperEnergyRamp_one _ _ _ h]
    have hx : max (E⁻¹*p.1) 0 = E⁻¹ * max p.1 0 := by
      rw [mul_max_of_nonneg _ _ (inv_pos.mpr hE).le,mul_zero]
    simp [energySymbol,firstMoment,hp,smul_eq_mul,hx]
  · simp [energySymbol,firstMoment,hp]

theorem plateau_right {E : ℝ} (hE : 0 < E) (l : ℕ) :
    S.cut (E*l) * S.read (auxSymbol (actualPlateauMoment l) E) =
      (↑E⁻¹ : ℂ) • S.HP (E*l) := by
  rw [← plateau_left S hE l,JointSpectrum.cut,
    ← S.mul (auxSymbol_bounded (actualPlateauMoment_bounded l) _) (energySymbol_bounded _),
    ← S.mul (energySymbol_bounded _) (auxSymbol_bounded (actualPlateauMoment_bounded l) _)]
  congr 1
  funext p
  exact mul_comm _ _

#print axioms XuGap.NativeSchwartz.plateau_left
#print axioms XuGap.NativeSchwartz.plateau_right
end XuGap.NativeSchwartz
