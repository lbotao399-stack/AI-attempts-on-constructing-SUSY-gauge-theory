import PhysicalSelection.BeforeGrade
import XuGap.OriginalRNPhysicalChargeSeed851
import XuGap.OriginalRNPhysicalGroupSeed851
import XuGap.ActualCommonRNPhysicalGradeCode

/-! The grading and every charge band are entries of the very same
operator list used for the Poincare action and the heat matrix rows. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3200000
variable {H W I J G Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group G] [TopologicalSpace G]
    [Encodable I] [Encodable J] {S : JointSpectrum H}
    (F : ContinuumFields S.resolution (Bool × W))
    (T : ActualOriginalPoincareFiber (L := G) S) (g : I → G) (A : ℕ → H →L[ℂ] H)
    (hGen : IsTranslationGenerator S 0 (F.susy.P 0))

def physical_seed :=
  originalRNPhysicalChargeSeed851 hGen (fun _ => F.grade.sign)

def physical_sign_code (I : Type) [Encodable I] : ℕ :=
  Encodable.encode (.inl (Encodable.encode (.inl 0 : ℕ ⊕ (Bool × Fin 2 × ℕ))) : OriginalRNGroupIndex851 I)

local notation "B" => physical_seed F hGen
local notation "bg" => originalRNGroupSeed851 B T.W g A

omit [AddCommGroup W] [Module ℂ W] in
theorem physical_code : bg (physical_sign_code I) = F.grade.sign := by
  unfold physical_sign_code physical_seed
  rw [originalRNGroupSeed_code851]
  change originalRNPhysicalChargeSeed851 hGen (fun _ => F.grade.sign) _ = _
  rw [originalRNPhysicalChargeSeed_read851]
  rfl

variable (M : Bool × W → OriginalU06HeatFamily851 S) (b : J → Bool × W)
local notation "L" => (fun i : I => T.P (g i))
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L bg (M ∘ b))

omit [AddCommGroup W] [Module ℂ W] in
theorem physical_charge_mem (e : Bool) (i : Fin 2) (k : ℕ) :
    originalRNPhysicalChargeCol851 S F.susy hGen.cutoff e i k ∈ closure (range (D)) := by
  apply subset_closure
  let idx := (.inr (e,i,k) : ℕ ⊕ (Bool × Fin 2 × ℕ))
  refine ⟨originalRNGroupCompleteCode851 (ι := J) (.inl (Encodable.encode idx) : OriginalRNGroupIndex851 I),?_⟩
  rw [originalRNGroupCompleteRead851]
  change originalRNPhysicalChargeSeed851 hGen (fun _ => F.grade.sign) (Encodable.encode idx) = _
  rw [originalRNPhysicalChargeSeed_read851]
  rfl

variable [MeasurableSpace Λ] (p : Set Λ → H →L[ℂ] H) (P : ActualCentralPVM (F := F) p)
    (hd : Dense (↑(F.generated.map S.resolution.smooth.subtype) : Set H))
    (h0 : S.cut 0 F.vacuum = F.vacuum)
    (ht : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
      ∀ y : Momentum, ∀ v : S.resolution.smooth,
      S.translate y ((F.smear i f).act v) = (F.smear i (actualTestShift y f)).act (S.translate y v))
    (K : ActualOperators8Labels F)
    {a : G →* Module.End ℂ W} {z : G} (bare : ActualPrimaryBareFiber F T a z)
    (hw : ∀ l U, MeasurableSet U → Commute (p U) (T.W l : H →L[ℂ] H))

include P hd h0 ht K bare hw in
theorem physical_seed_center (n : ℕ) (U : Set Λ) (hu : MeasurableSet U) :
    Commute (p U) (B n) := by
  apply originalRNPhysicalChargeSeed_center851 p P hd h0 ht hGen K _ _ n U hu
  intro _ E he
  rw [(before_grade bare hd).1]
  exact hw z E he

#print axioms XuGap.NativeSchwartz.physical_seed
#print axioms XuGap.NativeSchwartz.physical_sign_code
#print axioms XuGap.NativeSchwartz.physical_code
#print axioms XuGap.NativeSchwartz.physical_charge_mem
#print axioms XuGap.NativeSchwartz.physical_seed_center
end XuGap.NativeSchwartz
