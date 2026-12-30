import SelectedSector.Selected
import SelectedSector.Shared

/-! Combine the positive periodic measurement with a large component
of the original central measure. A common threshold on every
successful sector is not required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3900000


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


variable {M : Set Λ} (hM : MeasurableSet M)
    (hs : ∀ᵐ l ∂C.ν, l ∈ M → SiteSource (U l) C J D I neutral X₀.r)

include B₀ ha h w u hM hs in
theorem History.large (hm : H₀.matches P) {q₀ : ℝ} (hq : q₀ < C.ν.real M) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ A₁ ⊆ M, q₀ < C.ν.real A₁ ∧ ∃ δ, PatchGap C U J ξ A₁ δ := by
  obtain ⟨hp,hz,hb,hr,hi,_,_,he⟩ := H₀.tests B₀ ha h w u hm
  obtain ⟨R₀,hs₀,_⟩ := h.supply w B₀
  have hx : ∀ᵐ l ∂C.ν, l ∈ M → Realized (U l) C J ξ := by
    filter_upwards [hs,he] with l h₁ h₂ using fun hl => h₂ (h₁ hl)
  exact ⟨hp,hz,hb,hr,hi,hs₀.shared hM hq hx⟩

include B₀ ha h w u hM hs in
theorem History.pair_component (hm : H₀.matches P) (rev : Reverses F (false,s) a)
    {q₀ : ℝ} (hq : q₀ < C.ν.real M) (hmass : 1/2 < C.ν.real M) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ A₁ ⊆ M, q₀ < C.ν.real A₁ ∧ ∃ δ, PatchGap C U J ξ A₁ δ ∧
      ∃ l k, l ∈ A₁ ∧ k ∈ A₁ ∧ l ≠ k ∧
        point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
        point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) := by
  obtain ⟨hp,hz,hb,hr,hi,A₁,hA,hq₁,δ,hδ⟩ :=
    H₀.large B₀ ha h w u hM hs hm (max_lt hq hmass)
  obtain ⟨V⟩ := split_of_square rev hr hi (u.square (C:=C) B₀ J.chiral ha)
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := H₀.tests B₀ ha h w u hm
  obtain ⟨l,k,hl,hk,hne,_,_,h₁,h₂⟩ :=
    V.covered hv (lt_of_le_of_lt (le_max_right _ _) hq₁) (Eventually.of_forall hδ.pure)
  exact ⟨hp,hz,hb,hr,hi,A₁,hA,lt_of_le_of_lt (le_max_left _ _) hq₁,δ,hδ,l,k,hl,hk,hne,h₁,h₂⟩

#print axioms XuGap.SelectedSector.History.large
#print axioms XuGap.SelectedSector.History.pair_component
end XuGap.SelectedSector
