import SeaZero.Edge

/-! At fixed geometry the error is uniform over all Borel disk tests on the original joint space. -/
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

theorem raw_compare (q : Spectator (bare r)) (j : ℕ) :
    score r (outgoing (stage r 0) x i l b) (mateAt (stage r 0) x l a) q (grid j) =
      raw (stage r j) x i l a b q := by
  rw [score_stage]
  unfold raw outgoing mateAt pairedFamily readRow
  rfl

theorem raw_zero (q : Spectator (bare r)) :
    value (bare r) (outgoing (stage r 0) x i l b) (mateAt (stage r 0) x l a) q =
      raw (bare r) x i l a b q := by
  unfold raw outgoing mateAt pairedFamily readRow
  rfl

theorem raw_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ q : Spectator (bare r), Measurable q → (∀ z, ‖q z‖ ≤ 1) →
        ‖raw (stage r j) x i l a b q - raw (bare r) x i l a b q‖ ≤ grid j * K := by
  have hf : Controlled (stage r 0) (outgoing (stage r 0) x i l b) 1 := read_control _
  have hw : Controlled (stage r 0) (mateAt (stage r 0) x l a) 1 :=
    paired_control (read_control _)
  obtain ⟨K,hK,t⟩ := uniform_linear (r:=r) hf hw 1
  refine ⟨K,hK,?_⟩
  filter_upwards [grid_limit.eventually t] with j h q hq bq
  have e := h q hq bq
  rw [raw_compare,raw_zero,abs_of_pos (grid_pos j)] at e
  exact e

theorem disk_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ φ : Test, Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
        ‖(∫ z, φ z * polarity a b z ∂productLaw (stage r j) a b) -
          (∫ z, φ z * polarity a b z ∂edgeLaw r a b)‖ ≤ grid j * K := by
  obtain ⟨K,hK,t⟩ := raw_linear r (0,0,0,0) 0 0 a b
  refine ⟨K,hK,?_⟩
  filter_upwards [t] with j h φ hφ bφ
  rw [lift_at r (0,0,0,0) 0 0 a b j hφ bφ,
    ← edge_formula r (0,0,0,0) 0 0 a b hφ bφ,neg_sub_neg,← mul_sub,norm_mul,
    coefficient_unit,one_mul,norm_sub_rev]
  exact h _ (hφ.comp (joint_meas (s:=bare r) (.edge (0,0,0,0) 0))) (fun _ => bφ _)

#print axioms XuGap.SeaZero.raw_compare
#print axioms XuGap.SeaZero.raw_zero
#print axioms XuGap.SeaZero.raw_linear
#print axioms XuGap.SeaZero.disk_linear

end XuGap.SeaZero
