import SelectedSector.TablePull

/-! The full surface estimate is inherited by each linked sector,
with all three directions read in the same chart. There is no
countable intersection of exceptional direction sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3200000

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

include h e in
theorem Links.surface (a : ReadsTable (N.equiv Z) O P)
    (b : SignedSurface F J Y.R A O (commonTests F)) :
    SurfaceRemainders (Y.special N) A P (N.phi Z) where
  local_c := a.local_c b.local_c
  gradient ω hw i := by
    apply h.gradient N e
    simp only [a.gradient,N.phi_read,N.form]
    exact b.gradient ω hw i
  current ω hw u hu hp := by
    apply h.current N e
    simp only [a.ray,N.phi_read,N.ray]
    exact b.current ω hw u hu hp
  curl ω hw u hu hp := by
    unfold SpecialTensor.logPrimitive
    apply h.curl N e
    simp only [a.curl,N.phi_read,N.ray,N.form,Y.primitive_read]
    exact b.curl ω hw u hu hp

#print axioms XuGap.SelectedSector.Links.surface
end XuGap.SelectedSector
