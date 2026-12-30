import SelectedSector.SurveyHistory

/-! On the physical trajectory use the exact compact roster obtained
from the primary heat matrix coefficients. No initial central
probability, assembled sector, charge operator or selected Ward test.
The last estimate is explicitly quantified after reconstruction. -/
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

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q (originalFZLowerBar851 R.q R.c)} {X₀ : Sites} {g : G}

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {Y₀ J₁ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace Y₀] [MeasurableSpace Y₀]
    [Fintype J₁] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure Y₀} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set Y₀} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₁}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)

def Primary.wall (J₀ : Current (originalFZLowerQ851 R.bar R.lam R.c)
    (originalFZLowerBar851 R.q R.c) s) (Z : Catalogue W) : Prop :=
  ∀ j p i m k t b, ∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ, ∃ n ≥ n₀,
    ‖⟪value R.fields (R.roster b),(J₀.defect R.fields j n (p,Z.label i) (SelectedSector.center (Z.q m) k).val
      (R.fields.word (words R.fields (R.roster t))):H)⟫_ℂ‖ < ε

theorem Primary.history (M : CommonTests R.fields Z) (hw : R.wall J₀ Z)
    (ha : (∫ x, a.val x) = 1) (u : Correlations R.fields s I₀ P g X₀) (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, C.r = R.roster ∧
      ∃ X : ℕ → ActualGroundAtom R.fields, ∃ U : Bundle (R.heat T) X C,
        CommonSurvey U J₀ Z a ∧ (∀ᵐ l ∂C.ν, Registered U N ξ l) ∧
        GapSelection U N O I₀ neutral X₀.r ξ := by
  obtain ⟨Λ,m,⟨C₀⟩⟩ := R.common
  letI := m
  let C : Common S R.fields Λ := { C₀ with r := R.roster, dense := R.roster_dense }
  have w : WeakWall C J₀ Z := hw
  obtain ⟨X,U,t⟩ := (R.heat T).commonSurvey R.tags w a M
  obtain ⟨hp,hz,hb,hr,hi,he,hg⟩ := H₀.survey N O t ha u hm
  exact ⟨hp,hz,hb,hr,hi,Λ,m,C,rfl,X,U,t,he,hg⟩

#print axioms XuGap.SelectedSector.Primary.wall
#print axioms XuGap.SelectedSector.Primary.history
end XuGap.SelectedSector
