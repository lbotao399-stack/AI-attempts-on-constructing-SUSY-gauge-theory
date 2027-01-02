import SelectedSector.SurfaceTransfer

/-! The cut remainder for every realization of the same readout
map in a sector. The output map is fixed by the faithful labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000

section
variable {H W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} {Z : ContinuumSector S L (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (N : Laws J Z.fields) (O : Orbit J M B)
variable {α : Type} {ρ : SphereLaw} {G₀ : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A₀ : AngleModes ρ G₀ E₀} {m : ℕ} {T₀ : SlotTable E₀ W m}

def SurfaceAt (N : Laws J Z.fields) (O : Orbit J M B) (A : AngleModes ρ G₀ E₀)
    (T : SlotTable E₀ W m) (p : W →ₗ[ℂ] SlotSpace m) : Prop :=
  ∀ q : N.Space Z →ₗ[ℂ] SlotSpace m, (∀ v, q v = p (N.equiv Z v)) →
    SurfaceRemainders (O.special N) A ((pullSlots (N.equiv Z) T).extend q) (N.phi Z)

end

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}
open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)

variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector C.spectrum L (Bool × W)}
    (N : Laws J Z.fields) (e : Z.fields = U.fields)
    [MeasurableSpace L] {B₀ : SpinKinematics Z.action} {M₀ : Motion Z}
    (Y : Orbit J M₀ B₀)
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E W)
    (P : WilsonTable E (N.Space Z))
variable {m : ℕ} {p : W →ₗ[ℂ] SlotSpace m} {T : SlotTable E W m}

include h e in
theorem Links.surfaceAt (b : SignedSurface F J Y.R A (T.extend p) (commonTests F)) :
    SurfaceAt (Z:=Z) N Y A T p := by
  intro q hp
  exact h.surface N e Y A (T.extend p) _ (pullSlots.read (N.equiv Z) T p q hp) b

#print axioms XuGap.SelectedSector.SurfaceAt
#print axioms XuGap.SelectedSector.Links.surfaceAt
end XuGap.SelectedSector
