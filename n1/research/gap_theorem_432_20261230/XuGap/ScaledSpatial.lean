import XuGap.ScaledWaves

/-!
# Spatial smearing of a rescaled real point field

A positive compact profile costs no energy powers. For the input
vacuum, right translation on the unit band acts as the identity.
Only that observation and contraction on the output are needed.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (D : ℝ → H →L[ℂ] H) (b : ContDiffBump (0:Spatial))

theorem JointSpectrum.left_unit (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.cut e * S.sliceWave e j t x = if j = 0 then S.sliceWave e j t x else 0 := by
  unfold JointSpectrum.sliceWave JointSpectrum.cut
  rw [← S.mul (energySymbol_bounded _) (scaledSymbol_bounded _ _ _ _)]
  by_cases hz : j = 0
  · rw [if_pos hz]
    apply congrArg S.read
    funext p
    by_cases hp : p.1 ≤ (e:ℝ)
    · simp [energySymbol,hp]
    · simp [energySymbol,hp,scaledSymbol,sliceSymbol,rescaledMomentum,hz,
        div_le_one e.property.1]
  · rw [if_neg hz,← S.zero]
    apply congrArg S.read
    funext p
    have hj : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    by_cases hp : p.1 ≤ (e:ℝ)
    · have he := ((div_le_one e.property.1).mpr hp).trans hj
      simp [energySymbol,hp,scaledSymbol,sliceSymbol,rescaledMomentum,hz,not_lt.mpr he]
    · simp [energySymbol,hp]

variable {D} {C : ℝ} {m : ℕ} {Ω : H}

variable [CompleteSpace H]

end XuGap
