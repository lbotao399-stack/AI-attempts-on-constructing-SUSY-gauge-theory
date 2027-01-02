import SelectedSector.SectorTests
import SelectedSector.AtThreshold
import SelectedSector.Bias

/-! A single successful pure sector and a common threshold for a
pair, now from the original vacuum, spatial and weak pressure tests.
The bias condition compares the common scalar reading with the
fraction of the central probability carrying actual site estimates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 4500000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
variable {I : Labels b q bar} {D : Catalogue W}
variable {a : OriginalRealCompactTest} {X₀ : Sites} {g : G}
open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₀}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)
variable {A₀ : Cells Λ} {extra : ℕ → List (ActualGroundAtom F)}
variable (B₀ : Tags F Q bar) (ha : (∫ x, a.val x) = 1)
    (h : WordTests C (fun l => (U l).fields) A₀ J D a extra)
    (w : WeakWall C J D) (u : Correlations F s I P g X₀)


variable {M : Set Λ}
    (hs : ∀ᵐ l ∂C.ν, l ∈ M → SiteSource (U l) C J D I neutral X₀.r)

include B₀ ha h w u hs in
theorem History.selected (hm : H₀.matches P) (hM : C.ν M ≠ 0) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ l ∈ M, ∃ δ, AtThreshold (U l) C J ξ δ := by
  obtain ⟨hp,hz,hb,hr,hi,_,_,he⟩ := H₀.tests B₀ ha h w u hm
  refine ⟨hp,hz,hb,hr,hi,?_⟩
  by_contra! hbad
  apply hM
  apply measure_mono_null _ (ae_iff.mp (hs.and he))
  intro l hl hh
  obtain ⟨δ,hδ⟩ := (hh.2 (hh.1 hl)).physical
  exact hbad l hl δ hδ

include B₀ ha h w u hs in
theorem History.signed (hm : H₀.matches P)
    (hM : |(⟪(F.vacuum:H),single F (false,s) a⟫_ℂ).re| <
      (2*C.ν.real M - 1)*Real.sqrt ξ.re) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ l k δ, l ∈ M ∧ k ∈ M ∧ l ≠ k ∧ AtThreshold (U l) C J ξ δ ∧
      AtThreshold (U k) C J ξ δ ∧
      point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
      point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) := by
  letI := C.probability
  obtain ⟨hp,hz,hb,hr,hi,_,hv,he⟩ := H₀.tests B₀ ha h w u hm
  have hx : ∀ᵐ l ∂C.ν, l ∈ M → Realized (U l) C J ξ := by
    filter_upwards [hs,he] with l h₁ h₂ using fun hl => h₂ (h₁ hl)
  have h₀ := C.read (single F (false,s) a) univ MeasurableSet.univ
  rw [Measure.restrict_univ,C.P.one,ContinuousLinearMap.one_apply] at h₀
  rw [←h₀] at hM
  obtain ⟨l,k,lm,km,hne,hl,hk,h₁,h₂⟩ :=
    meet_both (r:=(Real.sqrt ξ.re:ℂ)) (C.integrable _) (Real.sqrt_pos.mpr hr)
      ((u.square (C:=C) B₀ J.chiral ha).mono fun _ hy => (roots hr hi hy).2) hM hv hx
  obtain ⟨δ,h₃,h₄⟩ := Realized.together hl hk
  exact ⟨hp,hz,hb,hr,hi,l,k,δ,lm,km,hne,hl.threshold h₃,hk.threshold h₄,h₁,h₂⟩

include B₀ ha h w u hs in
theorem History.reversed (hm : H₀.matches P) (rev : Reverses F (false,s) a)
    (hM : 1/2 < C.ν.real M) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ l k δ, l ∈ M ∧ k ∈ M ∧ l ≠ k ∧ AtThreshold (U l) C J ξ δ ∧
      AtThreshold (U k) C J ξ δ ∧
      point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
      point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) := by
  have hr := (H₀.lower hm).2.2.2.1
  apply H₀.signed B₀ ha h w u hs hm
  rw [rev.centered,Complex.zero_re,abs_zero]
  exact mul_pos (by linarith) (Real.sqrt_pos.mpr hr)

#print axioms XuGap.SelectedSector.History.selected
#print axioms XuGap.SelectedSector.History.signed
#print axioms XuGap.SelectedSector.History.reversed
end XuGap.SelectedSector
