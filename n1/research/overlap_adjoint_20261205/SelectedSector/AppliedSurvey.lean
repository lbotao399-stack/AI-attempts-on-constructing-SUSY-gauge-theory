import SelectedSector.PairPositive
import SelectedSector.PrimaryHistory

/-! Capture the physical register before applying the site tests.
The lower estimate for the actual A pair comes from one magnetic
margin, with no fitted infinite-volume two-point number. -/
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

variable (E₀ : Schedule H₀.p H₀.c) (T₀ : Period → Cutoff → Table W)

theorem Primary.prepare (M : CommonTests R.fields Z) (hw : R.wall J₀ Z)
    (a : OriginalRealCompactTest) :
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, C.r = R.roster ∧
      ∃ X : ℕ → ActualGroundAtom R.fields, ∃ U : Bundle (R.heat T) X C,
        CommonSurvey U J₀ Z a := by
  obtain ⟨Λ,m,⟨C₀⟩⟩ := R.common
  letI := m
  let C : Common S R.fields Λ := { C₀ with r := R.roster, dense := R.roster_dense }
  have w : WeakWall C J₀ Z := hw
  obtain ⟨X,U,t⟩ := (R.heat T).commonSurvey R.tags w a M
  exact ⟨Λ,m,C,rfl,X,U,t⟩

theorem Primary.margin_survey (M : CommonTests R.fields Z) (hw : R.wall J₀ Z)
    (ha : (∫ x, a.val x) = 1) (u : Correlations R.fields s I₀ P g X₀)
    (z : SlabLimits R.M R.Ω H₀.p H₀.c (R.samples E₀ T₀))
    (w : Slabs) (hm : R.agree E₀ T₀ (w.pair (false,s)))
    {θ : ℝ} (ht : 0 < θ)
    (hb : H₀.margin (fun d t => R.massless E₀ T₀ d t (w.pair (false,s))) θ) :
    ξP = ξ ∧ θ * (S₂.lowerMargin / vacuumCeiling H₀.Cv S₂.x n) ≤ H₀.mass * ξ.re ∧
    0 < H₀.mass ∧ 0 < ξ.re ∧
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, C.r = R.roster ∧
      ∃ X : ℕ → ActualGroundAtom R.fields, ∃ U : Bundle (R.heat T) X C,
        CommonSurvey U J₀ Z a ∧ (∀ᵐ l ∂C.ν, Registered U N ξ l) ∧
        GapSelection U N O I₀ neutral X₀.r ξ := by
  obtain ⟨hy,hz,hr⟩ := R.positive H₀ E₀ T₀ J₀.chiral ha u z w hm ht hb
  have hn : ξ ≠ 0 := fun e => hr.ne' (by rw [e,Complex.zero_re])
  obtain ⟨Λ,m,C,e,X,U,t⟩ := R.prepare T M hw a
  letI := m
  refine ⟨P.same,hy,hz,hr,Λ,m,C,e,X,U,t,t.registered N ha u,fun B₁ hB c h₀ h₁ hs => ?_⟩
  obtain ⟨A₁,hA,hc₁,d,hd,hg⟩ := t.patch N O ha u hn hB h₁ hs
  have hne : A₁.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,measureReal_empty] at hc₁
    exact not_lt_of_ge h₀ hc₁
  obtain ⟨l,hl⟩ := hne
  exact ⟨A₁,hA,hc₁,d,hd,hg,l,hl,hg l hl⟩

#print axioms XuGap.SelectedSector.Primary.prepare
#print axioms XuGap.SelectedSector.Primary.margin_survey
end XuGap.SelectedSector
