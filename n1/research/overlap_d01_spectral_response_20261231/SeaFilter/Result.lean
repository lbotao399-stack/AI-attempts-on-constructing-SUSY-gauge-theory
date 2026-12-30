import SeaFilter.Height
import SeaFilter.Labels
import SeaFilter.Sign

/-! One adjacent bare pair at the original positive sea. The phase-corrected measurement has a product representation and an exact prediction cost. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)

include hs

theorem heights :
    IsFiniteMeasure (law s) ∧ (law s).real Set.univ = amplitude s ∧
    (∀ᵐ c ∂law s, c ∈ Set.Ioo (0:ℝ) 1) ∧
    retained s.reference.geometry.n / 8 ≤ (law s).real middle ∧
    ∀ v : ℝ → ℂ, Measurable v → (∀ c, ‖v c‖ ≤ 1) →
      -(coefficient (s:=s) x i l * hit s x i l a v) = ∫ c, v c ∂law s :=
  ⟨finite_law hs,height_total hs,height_support hs,middle_mass hs,
    fun _ hv bv => (common_hit hs hv bv x i l a).trans (represent_common hs hv bv)⟩

theorem joint :
    IsFiniteMeasure (productLaw s a b) ∧
    (productLaw s a b).real Set.univ = amplitude s / 2 ∧
    (∫ z, polarity a b z ∂productLaw s a b) = 0 ∧
    ∀ φ : Test, Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
      -(coefficient (s:=s) x i l * value s (outgoing s x i l b) (mateAt s x l a)
        (φ ∘ jointReport (.edge x i))) =
        ∫ z, φ z * polarity a b z ∂productLaw s a b :=
  ⟨product_finite hs a b, product_mass hs a b, sign_balanced hs a b,
    fun _ hv bv => joint_formula hs x i l a b hv bv⟩

theorem recording {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace) :
    let d := recovered s x i l a b m
    IsLeast (costs s a b m) ((amplitude s / 2 - d) / 2) ∧
    IsGreatest (positive_scores s (outgoing s x i l b) (mateAt s x l a) (record s x i m)) (d / 2) ∧
    (d = amplitude s / 2 ↔
      ∃ q : Test, Measurable[m] q ∧ binary q ∧ q =ᵐ[productLaw s a b] polarity a b) :=
  ⟨best_prediction hs x i l a b hm,positive_best hs x i l a b hm,exact_iff hs x i l a b hm⟩

theorem one_bit :
    let p := Walk.edge x i
    let f := outgoing s x i l b
    let g := mateAt s x l a
    let q := signTag (s:=s) p a b
    best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
    best s f g (reports p) = amplitude s / 2 ∧
    ‖value s f g q‖ = amplitude s / 2 ∧
    IsGreatest (positive_scores s f g (reports p)) (amplitude s / 4) ∧
    retained s.reference.geometry.n / 16 ≤
      ‖value s f g (fun P => q P * select middle P.2)‖ := by
  have t := sign_in_record hs x i l a b le_rfl (tag_joint (.edge x i) a b)
  have e := raw_table hs x i l a b
  dsimp only at e
  rw [negative_real hs,norm_neg,Complex.norm_real,Real.norm_of_nonneg (amplitude_pos hs).le] at e
  exact ⟨e.1,t.1,e.2.2.1,t.2,middle_read hs x i l a b⟩

#print axioms XuGap.SeaFilter.heights
#print axioms XuGap.SeaFilter.joint
#print axioms XuGap.SeaFilter.recording
#print axioms XuGap.SeaFilter.one_bit

end XuGap.SeaFilter
