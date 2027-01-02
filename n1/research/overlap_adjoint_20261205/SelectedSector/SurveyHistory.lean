import SelectedSector.RegisteredPatch
import SelectedSector.Comparison

/-! Same physical moment, compensated aggregate and threshold.
The one test with the vacuum and the one-sided four-point test
precede selection. Only the site estimates can be restricted to
a part of the central probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 4500000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

variable {B : SpinKinematics D.P.action} (N : Laws J₀ F) (O : SpinRegister D J₀ B)

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {Y₀ J₁ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace Y₀] [MeasurableSpace Y₀]
    [Fintype J₁] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure Y₀} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set Y₀} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₁}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)

def GapSelection (R : Bundle D X C) (N : Laws J₀ F) (O : SpinRegister D J₀ B)
    (I₀ : Labels b q bar) (neutral : Submodule ℂ E) (r : ℕ → ℝ) (ξ : ℂ) : Prop :=
  ∀ M : Set Λ, MeasurableSet M → ∀ c : ℝ, 0 ≤ c → c < C.ν.real M →
    (∀ᵐ l ∂C.ν, l ∈ M → SiteTests R N O I₀ neutral r l) →
      ∃ A₁ ⊆ M, c < C.ν.real A₁ ∧ ∃ d, PatchGap C R.raw J₀ ξ A₁ d ∧
        (∀ l ∈ A₁, RegisteredGap R N ξ d l) ∧
        ∃ l ∈ A₁, RegisteredGap R N ξ d l

variable (t : CommonSurvey R J₀ Z a) (ha : (∫ x, a.val x) = 1)
    (u : Correlations F s I₀ P g X₀)

include t ha u in
omit [T2Space L] in
theorem History.survey (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ l ∂C.ν, Registered R N ξ l) ∧ GapSelection R N O I₀ neutral X₀.r ξ := by
  obtain ⟨hp,hz,hb,hr,hi⟩ := H₀.lower hm
  have hn : ξ ≠ 0 := fun e => hr.ne' (by rw [e,Complex.zero_re])
  refine ⟨hp,hz,hb,hr,hi,t.registered N ha u,fun M hM c h0 hc hs => ?_⟩
  obtain ⟨A₁,hA,hc₁,d,hd,hg⟩ := t.patch N O ha u hn hM hc hs
  have hne : A₁.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,measureReal_empty] at hc₁
    exact not_lt_of_ge h0 hc₁
  obtain ⟨l,hl⟩ := hne
  exact ⟨A₁,hA,hc₁,d,hd,hg,l,hl,hg l hl⟩

#print axioms XuGap.SelectedSector.GapSelection
#print axioms XuGap.SelectedSector.History.survey
end XuGap.SelectedSector
