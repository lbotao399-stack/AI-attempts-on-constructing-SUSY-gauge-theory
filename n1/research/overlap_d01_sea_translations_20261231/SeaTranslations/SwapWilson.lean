import SeaTranslations.Symmetry
import SeaTranslations.Swap

/-! Transport the whole Wilson sum by an axis interchange. Its spin lift need not be a coordinate permutation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

variable {i j : Fin 4} (h : i ≠ j)

theorem swap_term (U : Config n) (k : Fin 4) :
    let p := Equiv.swap i j
    (interchange h).actOp (wilsonLap U (p k) +
      liftSpin (gammaSpin (p k)) * wilsonDiff U (p k)) =
    wilsonLap (renameLinks p U) k +
      liftSpin (gammaSpin k) * wilsonDiff (renameLinks p U) k := by
  simp only [wilsonLap,wilsonDiff,map_add,map_sub,BasisMove.act_one,map_mul,map_smul,
    BasisMove.act_star,swap_gamma,swap_shift]

theorem swap_wilson (U : Config n) :
    (interchange h).actOp (wilsonX U) = wilsonX (renameLinks (Equiv.swap i j) U) := by
  rw [wilsonX,map_add,map_neg,BasisMove.act_one,map_sum,wilsonX]
  apply congrArg (-1 + ·)
  rw [← Equiv.sum_comp (Equiv.swap i j)
    (fun k => (interchange h).actOp (wilsonLap U k + liftSpin (gammaSpin k) * wilsonDiff U k))]
  exact Finset.sum_congr rfl (fun k _ => swap_term h U k)

def exchangeAxes (h : i ≠ j) : Symmetry n where
  basis := interchange h
  move := renameLinks (Equiv.swap i j)
  compatible := compose_charge (spin_charge _) (sites_charge _)
  law := rename_integral _
  density U β := rename_density _ β U
  wilson := swap_wilson h

theorem swap_forward (U : Config n) (k : Fin 4) :
    (interchange h).actOp (forward U (Equiv.swap i j k)) =
      forward (renameLinks (Equiv.swap i j) U) k := by
  rw [forward,map_mul,swap_gamma,swap_shift]
  rfl

#print axioms XuGap.SeaTranslations.swap_term
#print axioms XuGap.SeaTranslations.swap_wilson
#print axioms XuGap.SeaTranslations.exchangeAxes
#print axioms XuGap.SeaTranslations.swap_forward

end XuGap.SeaTranslations
