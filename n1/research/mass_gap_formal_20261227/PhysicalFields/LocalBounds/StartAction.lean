import LocalBounds.EndpointWords
import LocalBounds.TransferSix

/-!
# Transfer the unfiltered initial identity to every compact inverse

The common angular primitive and the two correction terms are chosen
before selecting a test, scale ratio, or vacuum column.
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

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem Compose.transfer_charge (q : Charges g φ) (he : 0 < e) (z : Z)
    (d : CompactTransfer) (X : Op H) :
    operatorTest m e d (dotted q he.le (dottedWeights z) X) = waveQ q he.le d z X := by
  rw [dotted,map_sum]
  change _ = dotted q he.le (dottedWeights z) (operatorTest m e d X)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,tested_bracket m e d _ (bar_motion q he i)]

theorem Compose.transfer_generator (g : Generators m) (he : 0 < e) (z : Z)
    (d : CompactTransfer) (X : Op H) :
    operatorTest m e d (partialSum g he.le (rayWeights z) X) = waveP g he.le d z X := by
  rw [partialSum,map_sum]
  change _ = partialSum g he.le (rayWeights z) (operatorTest m e d X)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,tested_bracket m e d _ (momentum_motion g he i)]

theorem Compose.transfer_start (he : 0 < e) (d : CompactTransfer)
    (cx : CauchySeq (fun j => cutAt s e (x j (1/2)).a))
    (cy : CauchySeq (fun j => cutAt s e (y j (-(1/2))).a))
    (h : cauchySix (separatedSix v x y) 1 e)
    (tests : ∀ j, PairTests (x j) (y j) v (waveRead m he.le d) B)
    {K X Y : Op H}
    (identity : startWord v x y e = partialSum g he.le (rayWeights z) K +
      dotted q he.le (dottedWeights z) X + partialSum g he.le (rayWeights z) Y) :
    Tendsto (fun j => (physicalPair he d (tests j)).U) atTop
      (𝓝 (waveP g he.le d z K + waveQ q he.le d z X + waveP g he.le d z Y)) := by
  have a := start_limit he d cx cy h tests
  rw [identity,map_add,map_add,transfer_generator g he,transfer_charge q he,
      transfer_generator g he] at a
  exact a

abbrev Compose.SingleSeed (D : Submodule ℂ H) :=
  Momentum → ℕ → ℝ → Ops D × (Z →ₗ[ℂ] Ops D)

def Compose.radialSource (s : Sector D) (a b : SingleSeed D)
    (w : Momentum) (e _ρ : ℝ) : RayGradient (Ops D) (Op H) Z where
  x j t := (a w j (halfDistance t)).1
  y j t := (b w j (-halfDistance t)).1
  ex j t := (a w j (halfDistance t)).2
  ey j t := (b w j (-halfDistance t)).2
  read _ := cutAt s e

def Compose.sharedAxes (a b : SingleSeed D) (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w) :
    Prop :=
  ∀ j t, (a w j t).1 = ((x j t).center v).s ∧ (b w j t).1 = ((y j t).center v).s ∧
    (a w j t).2 z = (x j t).e ∧ (b w j t).2 z = (y j t).e

def Compose.angularSource (K : Momentum → ℝ → Z →ₗ[ℂ] Op H)
    (w : Momentum) (e _ρ : ℝ) : Z →ₗ[ℂ] Op H :=
  K w e

#print axioms XuGap.Compose.transfer_charge
#print axioms XuGap.Compose.transfer_generator
#print axioms XuGap.Compose.transfer_start
end XuGap
