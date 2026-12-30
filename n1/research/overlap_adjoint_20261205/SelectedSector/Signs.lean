import SelectedSector.PositiveSelection
import SelectedSector.Coverage

/-! Two disjoint selected pure sectors with the same positive
invariant mass floor, for measurements covering more than half the
original central probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000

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
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar} {τ : ℕ → ℝ} {D : Catalogue W}
variable {a : OriginalRealCompactTest} {d : Direction A}
open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₀}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)
variable (B₀ : Tags F Q bar) (h : Sample D₀) (ha : Anchored C s a)
    (u : Collision F s a ξ d I) (w : D₀.stress J D) (hτ : Tendsto τ atTop atTop)

include B₀ h ha u w hτ in
theorem History.covered (hm : H₀.matches P) (rev : Reverses F (false,s) a)
    {M : Set Λ} (hM : 1/2 < C.ν.real M)
    (hs : ∀ᵐ l ∂C.ν, l ∈ M → MeasuredSource (U l) C J D P I τ) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∃ l k, l ∈ M ∧ k ∈ M ∧ l ≠ k ∧ Realized (U l) C J ξ ∧ Realized (U k) C J ξ ∧
      point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
      point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) ∧
      ∃ δ, (U l).gap δ ∧ (U k).gap δ := by
  obtain ⟨hp,hz,hb,hr,hi,he⟩ := H₀.ready B₀ h ha u w hτ hm
  obtain ⟨V⟩ := split_of_square rev hr hi (u.square C B₀)
  have hx : ∀ᵐ l ∂C.ν, l ∈ M → Realized (U l) C J ξ := by
    filter_upwards [hs,he] with l h₁ h₂ using fun hl => h₂ (h₁ hl)
  obtain ⟨l,k,lm,km,hne,hl,hk,h₁,h₂⟩ := V.covered (h.point ha u.mass) hM hx
  exact ⟨hp,hz,hb,hr,hi,l,k,lm,km,hne,hl,hk,h₁,h₂,Realized.together hl hk⟩

include B₀ h ha u w hτ in
theorem History.both (hm : H₀.matches P) (rev : Reverses F (false,s) a)
    (hs : ∀ᵐ l ∂C.ν, MeasuredSource (U l) C J D P I τ) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ l ∂C.ν, Realized (U l) C J ξ) ∧
    ∃ l k, l ≠ k ∧ Realized (U l) C J ξ ∧ Realized (U k) C J ξ ∧
      point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
      point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) ∧
      ∃ δ, (U l).gap δ ∧ (U k).gap δ := by
  obtain ⟨hp,hz,hb,hr,hi,he⟩ := H₀.conull B₀ h ha u w hτ hm hs
  obtain ⟨V⟩ := split_of_square rev hr hi (u.square C B₀)
  obtain ⟨l,k,hne,hl,hk,h₁,h₂⟩ := V.both (h.point ha u.mass) he
  exact ⟨hp,hz,hb,hr,hi,he,l,k,hne,hl,hk,h₁,h₂,Realized.together hl hk⟩

#print axioms XuGap.SelectedSector.History.covered
#print axioms XuGap.SelectedSector.History.both
end XuGap.SelectedSector
