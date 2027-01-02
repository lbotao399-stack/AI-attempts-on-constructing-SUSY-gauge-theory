import SelectedSector.PrimaryCommon
import SelectedSector.LiveAlgebra
import SelectedSector.WordCharges

/-! From reflected word and heat data to all four supercharges on
a positive part of the actual common measure. The graphs on each
fiber are computed by the original normalized label variations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

variable {H W K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W]
    {S : JointSpectrum H} {T : JointSpectrum K}
    {F : ContinuumFields S.resolution (Bool × W)}
    {G : ContinuumFields T.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}
variable {Λ : Type} [MeasurableSpace Λ] (C : Common S F Λ)
    {L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector T L (Bool × W))

structure Reconstruction (C : Common S F Λ) (Z : ContinuumSector T L (Bool × W))
    (Q bar : Fin 2 → Module.End ℂ W) : Prop where
  pure : ∀ X : K →L[ℂ] K, GraphComm T.resolution.dense (Z.fields.fields univ) X →
    ∃ c : ℂ, X = c • 1
  words : WordCharges C Z Q bar
  algebra : ClosedAlgebra Z

section
variable {C} {Y : Λ → Type} [∀ l, NormedAddCommGroup (Y l)] [∀ l, InnerProductSpace ℂ (Y l)]
    [∀ l, CompleteSpace (Y l)] {P : ∀ l, JointSpectrum (Y l)}
    {U : ∀ l, Raw (P l) W L} {A : Set Λ} (h : Live C U A)

theorem Live.reconstruct [TopologicalSpace.SeparableSpace L]
    (l : Λ) (hl : l ∈ A) (B : Tags (U l).fields Q bar) :
    Reconstruction C (h.registry l hl).sector Q bar :=
  ⟨h.pure l hl,word_charges C _ (h.eligible l hl) (U l).translates B,h.algebra l hl⟩
end

open NativeSchwartz
variable {V J : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}
    (R : Primary D W L J)
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]
    {I : Type} [Encodable I] [Encodable J]

theorem Primary.reconstruct (P : Parameter R.P I) :
    ∃ Λ : Type, ∃ m : MeasurableSpace Λ, letI := m
      ∃ C : Common S R.fields Λ, ∃ X : ℕ → ActualGroundAtom R.fields,
        ∃ B : Bundle (R.heat P) X C, Sample B.roster ∧
          ∃ A, ∃ h : Live C B.raw A, ∀ l, ∀ hl : l ∈ A,
            Reconstruction C (h.registry l hl).sector
              (originalFZLowerQ851 R.bar R.lam R.c) (originalFZLowerBar851 R.q R.c) := by
  obtain ⟨Λ,m,C,X,B,hs,A,h⟩ := R.live P
  letI := m
  exact ⟨Λ,m,C,X,B,hs,A,h,fun l hl => h.reconstruct l hl (B.tags R.tags l)⟩

#print axioms XuGap.SelectedSector.Reconstruction
#print axioms XuGap.SelectedSector.Live.reconstruct
#print axioms XuGap.SelectedSector.Primary.reconstruct
end XuGap.SelectedSector
