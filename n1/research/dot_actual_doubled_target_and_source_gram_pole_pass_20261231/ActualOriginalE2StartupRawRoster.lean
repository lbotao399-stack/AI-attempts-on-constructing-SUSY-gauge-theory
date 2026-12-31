import ActualOriginalE2RawDensityMarkSplit
import ActualOriginalE2StartupNormalizedHit

/-! Exact source input for the old first chronological marked
generator, after extracting the actual common startup scalar.
No relative force quotient. Each force term is indexed by a
true two-sided physical strike and actual positive plaquette;
the ordinary trace/triple roster carries the ordinary
normalized startup weight once. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualU03StartupGaugeDensity948
open XuGap.OriginalMeasure.Occupied ExteriorAlgebra
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualOldStartupForce (β:ℝ)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3):ℂ:=
  (2/(β:ℂ))*
    ((-1/2:ℂ)*∑p∈actualOldPhysicalDensityHitRoster (x,ν),
      actualOldStartupNormDensityHit (colorRotation (x,ν) a) β p U+
    ∑b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*
      ((-1/2:ℂ)*∑p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν),
        actualOldStartupNormDensityHit (colorRotation (retreat x ν,ν) b) β p U))

theorem actualOldWeightedForceStartup (β:ℝ)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3):
    originalWeightedForce β U x ν a=
      (startupScalar β:ℂ)^(6*n^4)*actualOldStartupForce β U x ν a:=by
  rw [actualOldWeightedForceDensityHits]
  unfold actualOldStartupForce
  have hx (e:Link n)(b:Fin 3):
      (∑p∈actualOldPhysicalDensityHitRoster e,
        actualOldPlaquetteDensityHit (colorRotation e b) β p U)=
      (startupScalar β:ℂ)^(6*n^4)*
        ∑p∈actualOldPhysicalDensityHitRoster e,
          actualOldStartupNormDensityHit (colorRotation e b) β p U:=by
    simp_rw [actualOldStartupDensityHit]
    rw [Finset.mul_sum]
  simp_rw [hx]
  have hb:
      (∑b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*
        ((-1/2:ℂ)*((startupScalar β:ℂ)^(6*n^4)*
          ∑p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν),
            actualOldStartupNormDensityHit (colorRotation (retreat x ν,ν) b) β p U)))=
      (startupScalar β:ℂ)^(6*n^4)*
        (∑b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*
          ((-1/2:ℂ)*∑p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν),
            actualOldStartupNormDensityHit (colorRotation (retreat x ν,ν) b) β p U)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hb]
  ring

def actualOldStartupForceRow (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Slot n→ℂ:=
  fun i=>if originalMinusSlot i then
    (1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
          (if (x,originalMinusIndex b,a)=i then actualOldStartupForce β U x ν a else 0)
    else 0

theorem actualOldE2ForceRowStartup (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    actualOldE2ForceRow β h t U x α=
      (startupScalar β:ℂ)^(6*n^4) • actualOldStartupForceRow β h t U x α:=by
  funext i
  unfold actualOldE2ForceRow actualOldStartupForceRow
  by_cases hi:originalMinusSlot i=true
  · simp only [hi,if_true,Pi.smul_apply,smul_eq_mul,actualOldWeightedForceStartup,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp <;> ring
  · simp [hi]

theorem actualOldGaugeFactorStartup (β:ℝ)(U:Config n):
    gaugeFactor β U=(startupScalar β:ℂ)^(6*n^4)*(startupGauge β U:ℂ):=by
  unfold gaugeFactor
  rw [literal_startup_gauge β U (actualOldStartupScalarPositive β).ne']
  push_cast
  rfl

/-- Physical old first marked exterior polynomial, with
common bare scalar removed exactly ONCE. The force mark
contains the actual replaced local normalized density factor
and other untouched factors. Its ordinary counterpart has
the original normalized startup product. -/
def actualOldE2NormalizedRawInput (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  gen (actualOldStartupForceRow β h t U x α)+
    (startupGauge β U:ℂ) • actualOldE2OrdinaryBra β h t U x α

theorem actualOldE2NormalizedRawInput_exact (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    originalWeightedE2Bra β h t U x α =
      (startupScalar β:ℂ)^(6*n^4) • actualOldE2NormalizedRawInput β h t U x α:=by
  rw [actualOldE2WeightedBraSplit,actualOldE2ForceRowStartup,actualOldGaugeFactorStartup]
  unfold actualOldE2NormalizedRawInput gen
  simp only [map_smul,smul_add,smul_smul]

theorem actualOldE2NormalizedRawInput_read (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n)):
    originalE2Read β h t U x α W =
      (startupScalar β:ℂ)^(6*n^4) *
        centeredField U (actualOldE2NormalizedRawInput β h t U x α*W):=by
  unfold originalE2Read
  rw [actualOldE2NormalizedRawInput_exact,smul_mul_assoc,map_smul,smul_eq_mul]

/-- E1 analog, ordinary actual startup weight and same
physical raw singleton; NOT a separate reference scalar. -/
def actualOldE1NormalizedRawInput (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  (startupGauge β U:ℂ) • originalE1Bra h t U x α

theorem actualOldE1NormalizedRawInput_read (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n)):
    originalE1Read β h t U x α W =
      (startupScalar β:ℂ)^(6*n^4) *
        centeredField U (actualOldE1NormalizedRawInput β h t U x α*W):=by
  unfold originalE1Read actualOldE1NormalizedRawInput
  rw [actualOldGaugeFactorStartup,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldE2NormalizedRawInput_read
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldE1NormalizedRawInput_read
