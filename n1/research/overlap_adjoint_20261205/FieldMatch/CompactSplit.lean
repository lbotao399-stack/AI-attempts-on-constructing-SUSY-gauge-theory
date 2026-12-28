import CutPowers
import XuGap.IdentitySmear

/-!
# Combining the two real tests on one core

The identity field is normalized after complexification. In particular
no separate convention for its imaginary test is needed.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 175000
set_option maxRecDepth 4900

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {a : Λ} {p : Bool} {w one : V} {encode : Hook.S → τ}

def splitTests (C : MultipletChart Z F) (encode : Hook.S → τ) : Prop :=
  ∀ f : SpaceTest, HasCompactSupport ⇑f →
    C.test f = (encode (testPart Complex.reCLM f),encode (testPart Complex.imCLM f))

theorem compact_of_real (t : splitTests C encode)
    (r : ∀ f : hookTests.compact, (P.read g q.positive hookTests a f).act =
      F.smear (encode f) p w) : compactMatch q C p w a := by
  intro f hf
  rw [r,r,MultipletChart.readTest,t f hf]
  rfl

theorem compact_centered (t : splitTests C encode) (unit : C.normalizedUnit one)
    (v : ℂ) (r : ∀ f : hookTests.compact, (P.read g q.positive hookTests a f).act =
      F.smear (encode f) false w - (v * ∫ x, (hookTests.val f x : ℂ)) • 1) :
    compactMatch q C false (w-v • one) a := by
  intro f hf
  rw [map_sub,map_smul,unit f hf,scalar_integral f hf,r,r]
  have k : C.readTest false f w =
      F.smear (encode (realTest f hf Complex.reCLM)) false w +
      Complex.I • F.smear (encode (realTest f hf Complex.imCLM)) false w := by
    rw [MultipletChart.readTest,t f hf]
    rfl
  rw [k]
  module

#print axioms XuGap.EnergyUnits.compact_of_real
#print axioms XuGap.EnergyUnits.compact_centered
end EnergyUnits
end XuGap
