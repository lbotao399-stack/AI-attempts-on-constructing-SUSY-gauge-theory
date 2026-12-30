import SelectedSector.TwoPoint
import SelectedSector.WeakWall
import SelectedSector.SiteSelection

/-! The same magnetic comparison, spatial coefficient, current,
vacuum tests and raw charge registers are used all the way to E4.
No supplied RN matrix, selected square, stress Ward identity or
exceptional set depending on uncountably many fields. -/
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

include B₀ ha h w u in
theorem History.tests (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ l ∂C.ν, (point (U l).fields (false,s))^2 = ξ) ∧
    (C.rn (single F (false,s) a) =ᵐ[C.ν] fun l => point (U l).fields (false,s)) ∧
    ∀ᵐ l ∂C.ν, SiteSource (U l) C J D I neutral X₀.r → Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi⟩ := H₀.lower hm
  obtain ⟨R₀,hs,hs₁,hw⟩ := h.supply w B₀
  have hn : ξ ≠ 0 := fun he => hr.ne' (by rw [he,Complex.zero_re])
  have hv : C.rn (single F (false,s) a) =ᵐ[C.ν] fun l => point (U l).fields (false,s) :=
    (R₀.carries_vacuum.mixed hs₁).trans (Eventually.of_forall fun l =>
      smear_point (U l).translates (U l).ground _ a ha)
  have sq : ∀ᵐ l ∂C.ν, (point (U l).fields (false,s))^2 = ξ := by
    filter_upwards [hv,u.square (C:=C) B₀ J.chiral ha] with l he hsq
    exact (congrArg (· ^ 2) he.symm).trans hsq
  obtain ⟨R⟩ := extraction_exists
  refine ⟨hp,hz,hb,hr,hi,sq,hv,?_⟩
  filter_upwards [hs.eligible,sq,hw.selected D B₀] with l he heq hc
  intro m
  exact m.application A.shell R he heq hn (hc he)

include B₀ ha h w u in
theorem History.actual (hm : H₀.matches P)
    (hs : ∀ᵐ l ∂C.ν, SiteSource (U l) C J D I neutral X₀.r) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ l ∂C.ν, Realized (U l) C J ξ) ∧ ∃ l, Realized (U l) C J ξ := by
  letI := C.probability
  obtain ⟨hp,hz,hb,hr,hi,_,_,he⟩ := H₀.tests B₀ ha h w u hm
  exact ⟨hp,hz,hb,hr,hi,hs.mp he,(hs.mp he).exists⟩

#print axioms XuGap.SelectedSector.History.tests
#print axioms XuGap.SelectedSector.History.actual
end XuGap.SelectedSector
