import SelectedSector.SiteSource
import SelectedSector.Signs

/-! A non-null set of successful raw site tests suffices for one
selected original sector. The common separation sequence and the
measured current are fixed before the choice of sector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
    {D₀ : Roster C S₁ (fun l => (U l).fields)}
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
variable {a : OriginalRealCompactTest} {d : Direction A}
open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₀}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)
variable (B₀ : Tags F Q bar) (h : Sample D₀) (ha : Anchored C s a)
    (u : Collision F s a ξ d I) (w : D₀.stress J D)

include B₀ h ha u w in
theorem History.site (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∀ᵐ l ∂C.ν, SiteSource (U l) C J D I neutral u.X.r → Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi⟩ := H₀.lower hm
  have hn : ξ ≠ 0 := fun he => hr.ne' (by rw [he,Complex.zero_re])
  obtain ⟨R⟩ := extraction_exists
  refine ⟨hp,hz,hb,hr,hi,?_⟩
  filter_upwards [u.selected B₀ h ha,w.selected D B₀] with l he hc
  intro m
  exact m.application A.shell R he.1 he.2 hn (hc he.1)

include B₀ h ha u w in
theorem History.one (hm : H₀.matches P) {M : Set Λ}
    (hM : C.ν M ≠ 0)
    (hs : ∀ᵐ l ∂C.ν, l ∈ M → SiteSource (U l) C J D I neutral u.X.r) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ l ∈ M, Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi,he⟩ := H₀.site B₀ h ha u w hm
  refine ⟨hp,hz,hb,hr,hi,?_⟩
  by_contra! hbad
  apply hM
  apply measure_mono_null _ (ae_iff.mp (hs.and he))
  intro l hl hh
  exact hbad l hl (hh.2 (hh.1 hl))

include B₀ h ha u w in
theorem History.siteConull (hm : H₀.matches P)
    (hs : ∀ᵐ l ∂C.ν, SiteSource (U l) C J D I neutral u.X.r) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∀ᵐ l ∂C.ν, Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi,he⟩ := H₀.site B₀ h ha u w hm
  exact ⟨hp,hz,hb,hr,hi,hs.mp he⟩

#print axioms XuGap.SelectedSector.History.site
#print axioms XuGap.SelectedSector.History.one
#print axioms XuGap.SelectedSector.History.siteConull
end XuGap.SelectedSector
