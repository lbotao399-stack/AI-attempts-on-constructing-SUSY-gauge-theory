import SelectedSector.DirectSelection

/-! The physical magnetic margin as a sufficient signal test.
Both stages use the original joint source. On the AP side the
massless comparison is made only for the fixed chiral pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 6000000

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

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {Y₀ J₁ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace Y₀] [MeasurableSpace Y₀]
    [Fintype J₁] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure Y₀} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set Y₀} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₁}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)

variable (E₀ : Schedule H₀.p H₀.c) (T₀ : Period → Cutoff → Table W)

theorem Primary.magnetic_selection (M : CommonTests R.fields Z) (hw : R.wall J₀ Z)
    (ha : (∫ x, a.val x) = 1) (sh : ScalarShell b q neutral)
    (u : SlabLimits R.M R.Ω H₀.p H₀.c (R.samples E₀ T₀)) (w : Slabs)
    (cal : h.ward.calibration H₀.p H₀.c (fun d t => R.samples E₀ T₀ d t (w.pair (false,s))))
    (four : ReflectedTest H₀.p H₀.c (R.samples E₀ T₀) (false,s) (R.reverseLabel (false,s)) w.h w.k)
    (en : SignedSurface R.fields J₀ O.axis A₀ (U₀.extend h.slots.read) (R.finiteTests E₀ T₀))
    (hm : R.agree E₀ T₀ (w.pair (false,s)))
    {θ : ℝ} (ht : 0 < θ)
    (hb : H₀.margin (fun d t => R.massless E₀ T₀ d t (w.pair (false,s))) θ) :
    let ξ := ⟪(R.Ω:H),ordered R.fields (false,s) a a⟫_ℂ
    θ * (S₂.lowerMargin / vacuumCeiling H₀.Cv S₂.x n) ≤ H₀.mass * ξ.re ∧
    0 < H₀.mass ∧ 0 < ξ.re ∧ ξ ≠ 0 ∧
    S.cut 0 (ordered R.fields (false,s) a a) = ξ • (R.Ω:H) ∧
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, C.r = R.roster ∧
      ∃ X : ℕ → ActualGroundAtom R.fields, ∃ U : Bundle (R.heat T) X C,
        CommonSurvey U J₀ Z a ∧ Exhaustion U N ξ ∧
        (∀ᵐ l ∂C.ν, ∃ d, RegisteredGap U N ξ d l) := by
  letI := H₀.period
  letI := H₀.cutoff
  have hc := R.tags.chiral s J₀.chiral
  have e := R.experiment E₀ T₀ w u hc (R.expectation hc ha)
  obtain ⟨h₁,h₂,h₃⟩ := H₀.margin_lower ht hb (H₀.transfer e hm)
  have sig := e.signal_iff.mpr (fun hz => h₃.ne' (by rw [hz,Complex.zero_re]))
  exact ⟨h₁,h₂,h₃,R.direct_selection T N O h E₀ T₀ M hw ha sh u w cal four en sig⟩

#print axioms XuGap.SelectedSector.Primary.magnetic_selection
end XuGap.SelectedSector
