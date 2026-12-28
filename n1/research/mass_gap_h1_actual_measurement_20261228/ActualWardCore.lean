import XuGap.ActualSpectralPowerCore
import XuGap.LocalVariation
import XuGap.FourGenerators
import XuGap.AxisMotion
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
theorem actualWardCore (grade : Grading T.resolution.smooth)
    (hEnergy : G.P 0=actualEnergyGenerator T)
    (hg : Commute (G.P 0) grade.core)
    (hq : ∀ i, G.Q i * grade.core = -(grade.core * G.Q i))
    (hb : ∀ i, G.bar i * grade.core = -(grade.core * G.bar i)) :
    WardCore G grade := by
  have p : EnergyCut (G.P 0) T.cut := hEnergy ▸ actualEnergyCut T
  exact ⟨T.resolution.tower G p T.intervals,(Commute.one_left _).add_left hg,hq,hb⟩

theorem actualGeneratorShift (j : Fin 4) (h : IsTranslationGenerator T j (G.P j))
    (y : Momentum) (v : T.resolution.smooth) :
    G.P j (T.translate y v) = T.translate y (G.P j v) := by
  apply Subtype.ext
  have hcut (n : ℕ) :
      T.cut n (G.P j (T.translate y v)) = T.cut n (T.translate y (G.P j v)) := by
    rw [h n (by positivity)]
    change T.read (momentumSymbol j n) (T.move y v) = T.cut n (T.move y (G.P j v))
    have hmove : Commute (T.move y) (T.cut n) := T.U_cut (splitPosition y) n
    rw [← ContinuousLinearMap.mul_apply (T.cut n) (T.move y), hmove.symm.eq,
      ContinuousLinearMap.mul_apply,h n (by positivity),← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply]
    unfold JointSpectrum.move JointSpectrum.U
    rw [← T.mul (momentum_bounded j n) (translationWave_bounded (splitPosition y)),← T.mul (translationWave_bounded (splitPosition y)) (momentum_bounded j n)]
    exact congrArg (fun f : FourMomentum → ℂ => T.read f v) (funext fun q => mul_comm _ _)
  exact tendsto_nhds_unique ((T.cut_tendsto (G.P j (T.translate y v))).congr' (Eventually.of_forall hcut))
    (T.cut_tendsto (T.translate y (G.P j v)))
#print axioms XuGap.actualWardCore
#print axioms XuGap.actualGeneratorShift
end XuGap
