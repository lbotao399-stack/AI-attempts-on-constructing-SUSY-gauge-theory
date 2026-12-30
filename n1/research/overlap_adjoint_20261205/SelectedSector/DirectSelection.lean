import SelectedSector.LabSurvey
import SelectedSector.APSurface
import SelectedSector.AppliedSurvey
import SelectedSector.PairCriterion
import SelectedSector.EmptyCalibration
import SelectedSector.FixedSignal

/-! One common source and one normalized antiperiodic table at
every stage. No sector-wise site estimates, fitted chiral number,
vacuum uniqueness or selected representation in the hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 5500000

open NativeSchwartz
variable {H W L I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J]
    {S : JointSpectrum H}
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D : Variations S V₀}
    (R : Primary D W L J) (T : Parameter R.P I)
variable {s : W}
    {J₀ : Current (originalFZLowerQ851 R.bar R.lam R.c) (originalFZLowerBar851 R.q R.c) s}
    {Z : Catalogue W} {a : OriginalRealCompactTest}
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

variable {B : SpinKinematics R.P.action} (N : Laws J₀ R.fields)
    (O : SpinRegister (R.heat T) J₀ B)

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {I₀ : Labels b q (originalFZLowerBar851 R.q R.c)} {X₀ : Sites}

variable {α : Type} {ρ : SphereLaw} {G₀ : SphereFlows α}
    {E₁ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    {A₀ : AngleModes ρ G₀ E₁} {m : ℕ} {U₀ : SlotTable E₁ W m}
    (h : CommonLab J₀ R.a R.z B.matrix R.P.action.positionEntry O.axis I₀ neutral X₀ A₀ U₀)
variable {Period Cutoff : Type*} {p : Filter Period} {c : Period → Filter Cutoff}
    [p.NeBot] [∀ d, (c d).NeBot] (E₀ : Schedule p c) (T₀ : Period → Cutoff → Table W)

theorem Primary.direct_selection (M : CommonTests R.fields Z) (hw : R.wall J₀ Z)
    (ha : (∫ x, a.val x) = 1) (sh : ScalarShell b q neutral)
    (u : SlabLimits R.M R.Ω p c (R.samples E₀ T₀)) (w : Slabs)
    (cal : h.ward.calibration p c (fun d t => R.samples E₀ T₀ d t (w.pair (false,s))))
    (four : ReflectedTest p c (R.samples E₀ T₀) (false,s) (R.reverseLabel (false,s)) w.h w.k)
    (en : SignedSurface R.fields J₀ O.axis A₀ (U₀.extend h.slots.read) (R.finiteTests E₀ T₀))
    (sig : Signal p c (fun d t => R.samples E₀ T₀ d t (w.pair (false,s)))) :
    let ξ := ⟪(R.Ω:H),ordered R.fields (false,s) a a⟫_ℂ
    ξ ≠ 0 ∧ S.cut 0 (ordered R.fields (false,s) a a) = ξ • (R.Ω:H) ∧
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, C.r = R.roster ∧
      ∃ X : ℕ → ActualGroundAtom R.fields, ∃ U : Bundle (R.heat T) X C,
        CommonSurvey U J₀ Z a ∧ Exhaustion U N ξ ∧
        (∀ᵐ l ∂C.ν, ∃ d, RegisteredGap U N ξ d l) := by
  have hc := R.tags.chiral s J₀.chiral
  have e := R.experiment E₀ T₀ w u hc (R.expectation hc ha)
  have hn := e.signal_iff.mp sig
  have he := (h.ward.calibration_iff e).mp cal
  have hh := (R.reflected_iff hc ha u w.h w.k).mp four
  have b₀ := (R.surface_iff E₀ T₀ J₀ A₀ (U₀.extend h.slots.read) O.axis u).mp en
  obtain ⟨Λ,m,C,hr,X,U,t⟩ := R.prepare T M hw a
  letI := m
  exact ⟨hn,hh,Λ,m,C,hr,X,U,t,t.gaps N O h ha hh he b₀ sh hn⟩

#print axioms XuGap.SelectedSector.Primary.direct_selection
end XuGap.SelectedSector
