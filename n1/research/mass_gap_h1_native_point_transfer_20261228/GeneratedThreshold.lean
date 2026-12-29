import D4Bridge.GeneratedSector
import D4Bridge.SectorConditions

/-! The same joint measure, vacuum, input fields, and Stone derivatives enter the physical threshold. Grading covariance needs no independently supplied central lift. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (F : ContinuumFields J.resolution (Bool × W)) (T : LorentzAction J Λ) (ρ : Λ →* Module.End ℂ W)
    (tag : ∀ i, F.parity i = i.1)
    (dense : Dense (↑(F.generated.map J.resolution.smooth.subtype) : Set H))
    (stable : ∀ t : ℝ, J.U (t • coordinateAxis 0) F.vacuum = F.vacuum)
    (simple : ∀ v : H, (∀ x : Momentum, J.U (splitPosition x) v = v) →
      v ∈ Submodule.span ℂ ({(F.vacuum : H)} : Set H))
    (fixed : ∀ g, (T.motion g).W F.vacuum = F.vacuum)
    (stone : ∀ j, ∀ v : J.resolution.smooth, HasDerivAt (fun t : ℝ => J.U (t • coordinateAxis j) v)
      (Complex.I • (F.susy.P j v : H)) 0)
    (hTrans : ∀ i (f : SpaceTest), HasCompactSupport ⇑f → ∀ y (v : J.resolution.smooth),
      J.translate y ((F.smear i f).act v) =
        (F.smear i (actualTestShift y f)).act (J.translate y v))
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      T.transform g ((F.smear i f).act v) =
        (F.smear (i.1,ρ g i.2) (actualShapePush (T.position g) f)).act (T.transform g v))

local notation "ZS" => generatedSector F T ρ tag dense stable simple fixed stone hTrans hCov

theorem generated_source_eq (z : Λ) (hz : ∀ g, z*g = g*z)
    (hp : ∀ x : Momentum, T.position z x = x)
    (atom : ∀ i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      (T.motion z).W ((F.smear i f).act v:H) =
        if F.parity i then -((F.smear i f).act (T.transform z v):H)
        else ((F.smear i f).act (T.transform z v):H)) :
    (ZS) = actualTaggedOriginalSector_fromSources F T ρ dense stable simple fixed stone
      z hz hp atom hTrans hCov := rfl


variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

/-- Build the sector from the original tests and apply the threshold to its own measurements. -/
theorem generated_threshold : thresholdForLabels (ZS) ρ tag :=
  label_threshold_of_covariance (ZS) ρ tag hCov rfl

#print axioms XuGap.NativeSchwartz.generated_source_eq
#print axioms XuGap.NativeSchwartz.generated_threshold
end XuGap.NativeSchwartz
