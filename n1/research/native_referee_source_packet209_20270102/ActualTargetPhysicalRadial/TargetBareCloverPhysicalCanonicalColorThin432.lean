import TargetBareCloverPhysicalRadialThin432
import TargetBareCloverCanonicalColorReentryThin432

/-! No hidden basis normalization in the actual doubled chart:
the canonical outgoing curvature t·T_2 has fine unit area (2L)^−2.
Its native iσ-coordinate is the literal radial angle −t/(8L²). -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open Matrix Complex
noncomputable section

theorem actualFirstNativeRadialAngleGenerator432(L:ℕ)(t:ℝ) :
    (rawFirstRadialAngle L t:ℂ) • colorBasis 2 =
      ((t/(4*(L:ℝ)^2):ℝ):ℂ) • actualPaperCanonicalGenerator432 2 := by
  rw [actualPaperCanonicalGenerator432,smul_smul]
  congr 1
  unfold rawFirstRadialAngle
  push_cast
  ring

theorem actualFirstNativeRadialSignal432 (L:ℕ)(t:ℝ) :
    (colorCoeff (radialPhase (rawFirstRadialAngle L t)).val 2:ℂ) =
      (Real.sin (rawFirstRadialAngle L t):ℂ) := by
  rw [←actualPaperPauliSignalNativeRead432,radialSignal]

theorem actualFirstNativeDoubledForwardSignal432 {n:ℕ+}
    (U:Paper.GaugeField (n*2))(x:Paper.Lattice n)(i j:Fin 4)(a:Fin 3) :
    fieldStrength U x i j a =
      (colorCoeff (face (seenLinks x U) i j true true).val a:ℂ) := by
  rw [←literal_colour,actualPaperPauliSignalNativeRead432]

end
end TargetBareClover
#print axioms TargetBareClover.actualFirstNativeRadialAngleGenerator432
#print axioms TargetBareClover.actualFirstNativeDoubledForwardSignal432
