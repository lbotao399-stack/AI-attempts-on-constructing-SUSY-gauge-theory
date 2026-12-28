import LocalBounds.CutAlgebra
import LocalBounds.OperatorTest
import LocalBounds.SiteFrame

/-!
# SmearedPair from the physical common-domain operators

The translation and charge ports are calculated on every word of
the common-domain algebra. They do not have to be supplied separately
on the six terms of each regularized pair.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

def Compose.waveRead (m : Motion s) (he : 0 ≤ e) (d : CompactTransfer) :
    Ops D →ₗ[ℂ] Op H :=
  (operatorTest m e d).toLinearMap.comp (cutWord s he)

def Compose.waveP (g : Generators m) (he : 0 ≤ e) (d : CompactTransfer) (z : Z) :
    Op H →L[ℂ] Op H :=
  (onBrackets (fun i => s.right he (g.π i)) (rayWeights z)).comp (operatorTest m e d)

def Compose.waveQ (q : Charges g φ) (he : 0 ≤ e) (d : CompactTransfer) (z : Z) :
    Op H →L[ℂ] Op H :=
  (onBrackets (q.physical.cutBar q.cut he) (dottedWeights z)).comp (operatorTest m e d)

theorem Compose.wave_translation (g : Generators m) (he : 0 < e)
    (d : CompactTransfer) (z : Z) (X : Ops D) :
    waveRead m he.le d (translationAction (generatorField g (direction z)) X) =
      waveP g he.le d z (cutWord s he.le X) := by
  rw [translationAction,LinearMap.smul_apply,generatorField]
  rw [weighted_commutator (waveRead m he.le d) X (fun i => g.π i)
    (fun i => (direction z i : ℂ)) Complex.I]
  change _ = partialSum g he.le (rayWeights z) (operatorTest m e d (cutWord s he.le X))
  refine Finset.sum_congr rfl fun i _ => ?_
  have b := g.bracket he i X
  rw [Continuum.Generators.omega,dif_pos he] at b
  have h : cutWord s he.le (g.π i * X - X * g.π i) =
      s.right he.le (g.π i) * cutWord s he.le X - cutWord s he.le X * s.right he.le (g.π i) := b
  change rayWeights z i • operatorTest m e d (cutWord s he.le (g.π i * X - X * g.π i)) = _
  rw [h,tested_bracket m e d _ (momentum_motion g he i)]

theorem Compose.wave_charge (q : Charges g φ) (he : 0 < e)
    (d : CompactTransfer) (z : Z) (X : Ops D) :
    waveRead m he.le d (rotatedAction (dottedField q z) false X) =
      waveQ q he.le d z (cutWord s he.le X) := by
  rw [rotatedAction,LinearMap.smul_apply,dottedField]
  rw [weighted_commutator (waveRead m he.le d) X (fun i => (q.Q i).dagger)
    (components (perp z)) descentPhase]
  change _ = dotted q he.le (dottedWeights z) (operatorTest m e d (cutWord s he.le X))
  refine Finset.sum_congr rfl fun i _ => ?_
  change dottedWeights z i •
    operatorTest m e d (cutWord s he.le ((q.Q i).dagger * X - X * (q.Q i).dagger)) = _
  rw [bar_bracket q he.le,tested_bracket m e d _ (bar_motion q he i)]

abbrev Compose.physicalSite (q : Charges g φ) (z : Z) (w : Momentum) :=
  SeparatedSite (dottedField q z) (generatorField g (direction z)) (generatorField g (coordinates w))

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {v : ℂ}
    {q : Charges g φ} {z : Z} {w : Momentum}

def Compose.physicalPair (he : 0 < e) (d : CompactTransfer)
    {x y : ℝ → physicalSite q z w} (tests : PairTests x y v (waveRead m he.le d) B) :
    SmearedPair (Ops D) B v (waveP g he.le d z) (waveQ q he.le d z) where
  Q := dottedField q z
  P := generatorField g (direction z)
  T := generatorField g (coordinates w)
  x := x
  y := y
  read := waveRead m he.le d
  lift := cutWord s he.le
  tests := tests
  translate _ X _ := wave_translation g he d z X
  charge _ X _ := wave_charge q he d z X

theorem Compose.physical_motion (he : 0 < e) (d : CompactTransfer)
    {x y : ℝ → physicalSite q z w} (tests : PairTests x y v (waveRead m he.le d) B) (t : ℝ) :
    HasDerivAt (physicalPair he d tests).W
      (waveP g he.le d z ((physicalPair he d tests).N t) +
        waveQ q he.le d z ((physicalPair he d tests).M t)) t :=
  (physicalPair he d tests).motion t

#print axioms XuGap.Compose.wave_translation
#print axioms XuGap.Compose.wave_charge
#print axioms XuGap.Compose.physical_motion
end XuGap
