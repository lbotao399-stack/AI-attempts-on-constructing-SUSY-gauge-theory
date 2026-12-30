import SeaTranslations.Bisector
import SeaTranslations.AxisDensity

/-! Swap two axes, both in the coordinate lattice and in the Clifford representation. -/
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

theorem bisector_gamma (k : Fin 4) :
    (bisector h).A * gammaSpin (Equiv.swap i j k) = -(gammaSpin k * (bisector h).A) := by
  unfold bisector
  simp only [smul_mul_assoc,mul_smul_comm,← smul_neg]
  congr 1
  by_cases a : k = i
  · subst k
    rw [Equiv.swap_apply_left,sub_mul,mul_sub,gamma_sq,gamma_sq]
    abel
  by_cases b : k = j
  · subst k
    rw [Equiv.swap_apply_right,sub_mul,mul_sub,gamma_sq,gamma_sq]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne a b,sub_mul,mul_sub,
    gamma_cliff i k (Ne.symm a),gamma_cliff j k (Ne.symm b)]
  abel

def interchange (h : i ≠ j) : BasisMove n :=
  composeMove (spin (bisector h)) (sites (siteAxes (Equiv.swap i j)))

omit [NeZero n] in
theorem swap_gamma (k : Fin 4) :
    (interchange (n:=n) h).actOp (liftSpin (gammaSpin (Equiv.swap i j k))) =
      liftSpin (gammaSpin k) := by
  rw [interchange,composition,BasisMove.act_eq _ (sites_spin _ _)]
  exact spin_swap _ _ _ (bisector_gamma h k)

theorem swap_shift (U : Config n) (k : Fin 4) :
    (interchange h).actOp (shift U (Equiv.swap i j k)) =
      shift (renameLinks (Equiv.swap i j) U) k := by
  rw [interchange,composition,rename_shift,spin_shift]

#print axioms XuGap.SeaTranslations.bisector_gamma
#print axioms XuGap.SeaTranslations.interchange
#print axioms XuGap.SeaTranslations.swap_gamma
#print axioms XuGap.SeaTranslations.swap_shift

end XuGap.SeaTranslations
