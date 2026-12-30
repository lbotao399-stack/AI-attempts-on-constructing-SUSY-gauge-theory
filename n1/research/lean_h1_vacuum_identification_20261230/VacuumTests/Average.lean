import VacuumTests.Kernel

/-! Apply one and the same Euclidean buffer after measuring a compact real bump. The result is the exact translate average of the point vector. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι)

omit [CompleteSpace H] in
theorem translate_smooth (J : JointSpectrum H) (z : Momentum) (x : H) :
    J.translate z (J.buffered x) = J.buffered (J.move z x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (J.borel_commute (translationWave_bounded (splitPosition z))
    bufferSymbol_bounded).eq x

omit [CompleteSpace H] in
theorem buffer_inner (J : JointSpectrum H) (x y : H) :
    ⟪J.buffer x,y⟫_ℂ = ⟪x,J.buffer y⟫_ℂ := by
  have hs : (fun p => star (bufferSymbol p)) = bufferSymbol := by
    funext p
    exact Complex.conj_ofReal _
  exact (J.starLaw bufferSymbol_bounded x y).trans (by rw [hs]; rfl)

def measured (f : SpaceTest) (c : ι →₀ ℂ) : H :=
  J.buffer (smear Z f c Z.fields.vacuum)

theorem average {f : SpaceTest} (hf : HasCompactSupport ⇑f) (c : ι →₀ ℂ) :
    measured Z f c = ∫ z, f z • J.move z (state Z c) := by
  have hi : Integrable (fun z => f z • J.move z (state Z c)) :=
    (f.continuous.smul (J.move_strong _)).integrable_of_hasCompactSupport hf.smul_right
  apply ext_inner_left ℂ
  intro x
  rw [measured,← buffer_inner,← integral_inner hi]
  change ⟪J.buffered x,smear Z f c Z.fields.vacuum⟫_ℂ = _
  rw [source_eval _ _ _ hf]
  apply integral_congr_ae
  filter_upwards with z
  rw [Z.translated_vacuum,translate_smooth,← state_pair,J.move_inner,neg_neg,inner_smul_right]

theorem at_origin (n : ℕ) (c : ι →₀ ℂ) :
    measured Z (localSample 0 n) c =
      ∫ z, (localBump 0 n).normed volume z • J.move z (state Z c) := by
  rw [average Z (localSample_compact _ _)]
  apply integral_congr_ae
  filter_upwards with z
  exact Complex.coe_smul _ _

#print axioms XuGap.VacuumTests.translate_smooth
#print axioms XuGap.VacuumTests.buffer_inner
#print axioms XuGap.VacuumTests.measured
#print axioms XuGap.VacuumTests.average
#print axioms XuGap.VacuumTests.at_origin

end XuGap.VacuumTests
