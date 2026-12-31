import SeaZero.Regret

/-! Uniform readout control for every sufficiently small positive mass at the given regulator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
def tuned (r : FixedRegulator) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : ActualU1ResidualStage where
  reference := r
  rho := t / r.spacing
  rho_nonneg := (div_pos ht r.spacing_pos).le
  mass_le_one := by rw [mul_div_cancel₀ _ r.spacing_pos.ne']; exact hu

theorem tuned_rho (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : 0 < (tuned r t ht hu).rho :=
  div_pos ht r.spacing_pos

theorem tuned_read (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (q : Spectator (bare r)) :
    score r (outgoing (stage r 0) x i l b) (mateAt (stage r 0) x l a) q t =
      raw (tuned r t ht hu) x i l a b q := by
  have he : (tuned r t ht hu).mass = t := mul_div_cancel₀ _ r.spacing_pos.ne'
  conv => lhs; arg 5; rw [← he]
  unfold raw outgoing mateAt pairedFamily readRow
  rfl

theorem raw_all :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ht : 0 < t) (hu : t ≤ 1),
      ∀ q : Spectator (bare r), Measurable q → (∀ z, ‖q z‖ ≤ 1) →
        ‖raw (tuned r t ht hu) x i l a b q - raw (bare r) x i l a b q‖ ≤ t * K := by
  have hf : Controlled (stage r 0) (outgoing (stage r 0) x i l b) 1 := read_control _
  have hw : Controlled (stage r 0) (mateAt (stage r 0) x l a) 1 :=
    paired_control (read_control _)
  obtain ⟨K,hK,e⟩ := uniform_linear (r:=r) hf hw 1
  refine ⟨K,hK,?_⟩
  filter_upwards [e] with t h ht hu q hq bq
  have d := h q hq bq
  rw [tuned_read r x i l a b t ht hu,raw_zero,abs_of_pos ht] at d
  exact d

theorem disk_all :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ht : 0 < t) (hu : t ≤ 1),
      ∀ φ : Test, Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
        ‖(∫ z, φ z * polarity a b z ∂productLaw (tuned r t ht hu) a b) -
          (∫ z, φ z * polarity a b z ∂edgeLaw r a b)‖ ≤ t * K := by
  let x₀ : Site r.geometry.n := (0,0,0,0)
  obtain ⟨K,hK,e⟩ := raw_all r x₀ 0 0 a b
  refine ⟨K,hK,?_⟩
  filter_upwards [e] with t h ht hu φ hφ bφ
  have hs := tuned_rho r t ht hu
  have he := (joint hs x₀ 0 0 a b).2.2.2 φ hφ bφ
  change -(coefficient (s:=bare r) x₀ 0 0 * raw (tuned r t ht hu) x₀ 0 0 a b
    (φ ∘ jointReport (s:=bare r) (.edge x₀ 0))) = _ at he
  rw [← he,← edge_formula r x₀ 0 0 a b hφ bφ,neg_sub_neg,← mul_sub,norm_mul,
    coefficient_unit,one_mul,norm_sub_rev]
  exact h ht hu _ (hφ.comp (joint_meas (s:=bare r) (.edge x₀ 0))) (fun _ => bφ _)

#print axioms XuGap.SeaZero.tuned
#print axioms XuGap.SeaZero.tuned_rho
#print axioms XuGap.SeaZero.tuned_read
#print axioms XuGap.SeaZero.raw_all
#print axioms XuGap.SeaZero.disk_all

end XuGap.SeaZero
