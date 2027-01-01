import SeaFour.Tensor
import SeaFour.Power

/-! Independent masks, rows, marks and partitions for each ordered pair of heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {ι κ : Type*} {I : Finset ι} {J : Finset κ}
variable {U : Config n} {t D : ℝ} (F : ι → Row n) (H : κ → Row n)
structure Walk (t : ℝ) where
  size : ℕ
  atMass : ℕ → ℝ
  sorted : Monotone atMass
  start : 0 ≤ atMass 0
  stop : atMass size ≤ t

def rightSize (U : Config n) (K L : ℝ → ℝ → Row n) (c d : ℝ) :=
  component U (dual (K c d)) c * component U (dual (L c d)) d

structure Panel (U : Config n) (I : Finset ι) (J : Finset κ) (t D : ℝ) where
  left : ℝ → ℝ → ι → ℂ
  second : ℝ → ℝ → κ → ℂ
  K : ℝ → ℝ → Row n
  L : ℝ → ℝ → Row n
  firstMark : ℝ → ℝ → Mark
  secondMark : ℝ → ℝ → Mark
  walk : ℝ → ℝ → Walk t
  unit : ∀ c ∈ spectrumRows U, ∀ d ∈ spectrumRows U, ∑ i ∈ I, ‖left c d i‖^2 ≤ 1
  other : ∀ c ∈ spectrumRows U, ∀ d ∈ spectrumRows U, ∑ i ∈ J, ‖second c d i‖^2 ≤ 1
  joint : ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, rightSize U K L c d ^ 2 ≤ D^2

variable (p : Panel U I J t D)

def account (c d : ℝ) :=
  bill U (synthesis I F (p.left c d)) (p.K c d) c t *
  bill U (synthesis J H (p.second c d)) (p.L c d) d t

theorem account_bound {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U) :
    account F H p c d ≤ fan I F U t c * fan J H U t d * rightSize U p.K p.L c d := by
  have v := fan_bound I F U t c (p.K c d) (p.left c d) (p.unit c hc d hd)
  have w := fan_bound J H U t d (p.L c d) (p.second c d) (p.other c hc d hd)
  refine (mul_le_mul v w (bill_nn _ _ _ _ _) ((bill_nn _ _ _ _ _).trans v)).trans ?_
  unfold rightSize
  exact le_of_eq (by ring)

#print axioms XuGap.SeaFour.Walk
#print axioms XuGap.SeaFour.rightSize
#print axioms XuGap.SeaFour.Panel
#print axioms XuGap.SeaFour.account
#print axioms XuGap.SeaFour.account_bound

end XuGap.SeaFour
