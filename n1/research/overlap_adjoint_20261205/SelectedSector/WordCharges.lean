import SelectedSector.WordGraph

/-! Graph reconstruction of all polarizations, including both
complex chiralities, by the same prescribed local descendants. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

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

structure WordCharges (C : Common S F Λ) (Z : ContinuumSector T L (Bool × W))
    (Q bar : Fin 2 → Module.End ℂ W) : Prop where
  left : ∀ u, wordGraph C Z.fields (fun l =>
    spinEval u (fun j => descendant Z.fields (Q j) l)) =
    ((chiral Z u).closure T.resolution.dense).space
  right : ∀ u, wordGraph C Z.fields (fun l =>
    spinEval (conj u) (fun j => descendant Z.fields (bar j) l)) =
    ((chiral Z u).reverse.closure T.resolution.dense).space
  real : ∀ u, wordGraph C Z.fields (fun l =>
    spinEval u (fun j => descendant Z.fields (Q j) l) +
    spinEval (conj u) (fun j => descendant Z.fields (bar j) l)) =
    ((hermitian Z u).closure T.resolution.dense).space

theorem word_charges (e : Eligible C T Z.fields) (ht : Translates T Z.fields)
    (B : Tags Z.fields Q bar) : WordCharges C Z Q bar := by
  constructor
  · intro u
    exact word_graph C e ht (keeps_Q Z u) (keeps_bar Z u)
      (fun p => (spectral_charge Z (translationWave_bounded p) u).1) _
      (fun l => (spin_descendant Z B u l).1)
  · intro u
    exact word_graph C e ht (keeps_bar Z u) (keeps_Q Z u)
      (fun p => (spectral_charge Z (translationWave_bounded p) u).2.1) _
      (fun l => (spin_descendant Z B u l).2)
  intro u
  exact word_graph C e ht (keeps_real Z u) (keeps_real Z u)
    (fun p => (spectral_charge Z (translationWave_bounded p) u).2.2) _
    (fun l => congrArg₂ (· + ·) (spin_descendant Z B u l).1 (spin_descendant Z B u l).2)

#print axioms XuGap.SelectedSector.WordCharges
#print axioms XuGap.SelectedSector.word_charges
end XuGap.SelectedSector
