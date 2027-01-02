import Su2Construction.DressOperator
import Su2Construction.TestSums

/-! Continuity is used only for a representative. Every estimated
polynomial is the one with the actual, unclipped operator. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {n k : ℕ} [NeZero n]
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}


structure MatrixBound (r : FixedRegulator) (A : r.gaugeConfig → Op r.geometry.n)
    (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖A U‖ ≤ a
  representative : ∃ B : r.gaugeConfig → Op r.geometry.n, Continuous B ∧
    ∀ U, gaugeDensity r.beta U ≠ 0 → B U = A U

variable {A B : r.gaugeConfig → Op r.geometry.n} {a b : ℝ}

theorem MatrixBound.apply (h : MatrixBound r A a) (U : r.gaugeConfig)
    (hu : gaugeDensity r.beta U ≠ 0) (v : r.slots → ℂ) {l : ℝ} (hv : len v ≤ l) :
    len (v ᵥ* A U) ≤ a*l :=
  (row_operator _ _).trans (mul_le_mul (h.bound U hu) hv (len_nonneg _) h.nonneg)

theorem MatrixBound.letter (h : MatrixBound r A a) (v : SourceRow r)
    (hv : Measurable v) {l : ℝ} (hl : 0 ≤ l)
    (hb : ∀ U, gaugeDensity r.beta U ≠ 0 → len (v U) ≤ l) :
    Presentation r μ (fun U => gen (v U ᵥ* A U)) (Real.sqrt μ⁻¹ * (a*l)) := by
  obtain ⟨D,hd,he⟩ := h.representative
  refine Presentation.agree ?_ (Presentation.letter (fun U => v U ᵥ* D U) _
    (row_measurable D hd _ hv) (mul_nonneg h.nonneg hl) ?_)
  · intro U hu
    dsimp only
    rw [he U hu]
  · intro U hu
    dsimp only
    rw [he U hu]
    exact h.apply U hu _ (hb U hu)

theorem WordBounds.dress (w : WordBounds r c f C L) (h : MatrixBound r A a) :
    Presentation r μ (dressed r c f A) (C * (Real.sqrt μ⁻¹)^k * (∏ i, L i) * a^k) := by
  obtain ⟨D,hd,he⟩ := h.representative
  have hq : Measurable (fun U j => f U j ᵥ* D U) :=
    measurable_pi_iff.mpr fun j => row_measurable D hd _ (measurable_pi_iff.mp w.rows j)
  have hn := Presentation.word (μ:=μ) c _ C (fun i => a*L i) w.coeff hq w.scalar
    (fun i => mul_nonneg h.nonneg (w.lengths i)) w.bounded (fun U hu j => by
      dsimp only
      rw [he U hu]
      exact h.apply U hu _ (w.sized U hu j))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  rw [show C * (Real.sqrt μ⁻¹)^k * (∏ i, L i) * a^k =
    C * ((Real.sqrt μ⁻¹)^k * (a^k * ∏ i, L i)) by ring]
  refine Presentation.agree ?_ hn
  intro U hu
  simp only [dressed,insertion,he U hu]

theorem overlap_bound (r : FixedRegulator) : MatrixBound r overlap 1 :=
  ⟨zero_le_one,overlap_contraction r.beta,overlap_representative r.beta⟩

theorem partial_bound (r : FixedRegulator) (d : ℕ) :
    MatrixBound r (partialOverlap d) (1 + 256*(1023/1024:ℝ)^d) :=
  ⟨by positivity,fun U h => polynomial_bound r.beta U h d,
    _,polynomial_continuous d,fun _ _ => rfl⟩

theorem tail_bound (r : FixedRegulator) (d : ℕ) :
    MatrixBound r (overlap - partialOverlap d) (256*(1023/1024:ℝ)^d) := by
  obtain ⟨A,hA,eA⟩ := (overlap_bound r).representative
  refine ⟨by positivity,fun U h => overlap_tail r.beta U h d,
    _,hA.sub (polynomial_continuous d),?_⟩
  intro U hu
  simp only [Pi.sub_apply,eA U hu]

end XuGap.Su2Construction
end
