import Su2Thermal.Smear

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {k : ℕ}

structure WordBounds (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (C : ℝ) (L : Fin k → ℝ) : Prop where
  coeff : Measurable c
  rows : Measurable f
  scalar : 0 ≤ C
  lengths : ∀ i, 0 ≤ L i
  bounded : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C
  sized : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i

def dressed (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (A : r.gaugeConfig → Op r.geometry.n) :
    SourcePolynomial r := insertion r c (fun U j => f U j ᵥ* A U)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressMap.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

def dressSource (r : FixedRegulator) (A : r.gaugeConfig → Op r.geometry.n)
    (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => ExteriorAlgebra.map (Matrix.vecMulLinear (A U)) (P U)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressOperator.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {n : Shape} {k : ℕ}
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}

theorem overlap_contraction (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) :
    ‖overlap U‖ ≤ 1 := by
  have hu := ActualU1MatrixSpectralU01.unitary_norm _
    (ActualU2GaugeMass.overlap_unitary_factor β U h)
  rw [overlap,norm_smul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  have hh := norm_add_le (1:Op n) (chir * polarity (wilsonH U))
  rw [norm_one,hu] at hh
  linarith

theorem polynomial_bound (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖partialOverlap d U‖ ≤ 1 + 256*(1023/1024:ℝ)^d := by
  calc
    _ = ‖overlap U - (overlap U - partialOverlap d U)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans
      (add_le_add (overlap_contraction β U h) (overlap_tail β U h d))

theorem overlap_representative (β : ℝ) :
    ∃ A : Config n → Op n, Continuous A ∧ ∀ U, gaugeDensity β U ≠ 0 → A U = overlap U := by
  refine ⟨fun U => (1/2:ℂ) • (1 + chir * polarityExtension (wilsonH U)),
    continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous))),?_⟩
  intro U h
  dsimp only
  rw [polarityExtension_eq_actual β U (actual_slack_admitted β U h)]
  rfl

theorem polynomial_continuous (d : ℕ) :
    Continuous (partialOverlap (n:=n) d) := by
  have hs : Continuous (fun U : Config n => slack (wilsonH U)) :=
    continuous_const.sub (continuous_const.smul (wilsonH_continuous.pow 2))
  unfold partialOverlap
  exact continuous_const.smul (continuous_const.add (continuous_const.mul
    ((continuous_const.smul wilsonH_continuous).mul
      (continuous_finset_sum _ (fun j _ => continuous_const.smul (hs.pow j))))))

theorem row_measurable (A : r.gaugeConfig → Op r.geometry.n)
    (ha : Continuous A) (v : SourceRow r) (hv : Measurable v) :
    Measurable (fun U => v U ᵥ* A U) := by
  refine measurable_pi_iff.mpr fun j => ?_
  simp only [Matrix.vecMul,dotProduct]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_iff.mp hv i).mul
      ((continuous_apply j).comp ((continuous_apply i).comp ha)).measurable

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressBound.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {n : Shape} {k : ℕ}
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressTelescope.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {n : Shape} {k : ℕ}
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}

theorem dressed_cons {f : r.gaugeConfig → Fin (k+1) → r.slots → ℂ}
    (A : r.gaugeConfig → Op r.geometry.n) :
    dressed r c f A = (fun U => gen (f U 0 ᵥ* A U)) *
      dressed r c (fun U (j : Fin k) => f U j.succ) A := by
  funext U
  simp only [dressed,insertion,Pi.mul_apply,blade,ExteriorAlgebra.ιMulti_apply,List.ofFn_succ,
    List.prod_cons,gen,mul_smul_comm]

theorem WordBounds.tail {f : r.gaugeConfig → Fin (k+1) → r.slots → ℂ}
    {L : Fin (k+1) → ℝ} (w : WordBounds r c f C L) :
    WordBounds r c (fun U (j : Fin k) => f U j.succ) C (fun j => L j.succ) :=
  ⟨w.coeff,measurable_pi_iff.mpr (fun j => measurable_pi_iff.mp w.rows j.succ),
    w.scalar,fun j => w.lengths j.succ,w.bounded,fun U hu j => w.sized U hu j.succ⟩

theorem WordBounds.difference (w : WordBounds r c f C L)
    {A B : r.gaugeConfig → Op r.geometry.n} {a b : ℝ}
    (ha : MatrixBound r A a) (hb : MatrixBound r B b) (he : MatrixBound r (A-B) (b-a)) :
    Presentation r μ (dressed r c f A - dressed r c f B)
      (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * (b^k - a^k)) := by
  induction k with
  | zero =>
    have h : dressed r c f A = dressed r c f B := by
      funext U
      simp [dressed,insertion,blade,ExteriorAlgebra.ιMulti_apply]
    simp only [h,sub_self,pow_zero,mul_zero]
    exact Presentation.zero
  | succ k ih =>
    have ht := (w.tail.dress (μ:=μ) ha)
    have he₀ := he.letter (μ:=μ) (fun U => f U 0) (measurable_pi_iff.mp w.rows 0)
      (w.lengths 0) (fun U hu => w.sized U hu 0)
    have hb₀ := hb.letter (μ:=μ) (fun U => f U 0) (measurable_pi_iff.mp w.rows 0)
      (w.lengths 0) (fun U hu => w.sized U hu 0)
    have hh := (he₀.mul ht).add (hb₀.mul (ih w.tail))
    convert hh using 1
    · rw [dressed_cons A,dressed_cons B]
      have hd : (fun U => gen (f U 0 ᵥ* (A-B) U)) =
          (fun U => gen (f U 0 ᵥ* A U)) - (fun U => gen (f U 0 ᵥ* B U)) := by
        funext U
        simp only [Pi.sub_apply,Matrix.vecMul_sub,gen,map_sub]
      rw [hd,sub_mul,mul_sub]
      abel
    · rw [Fin.prod_univ_succ,pow_succ,pow_succ,pow_succ]
      ring

theorem dress_error (w : WordBounds r c f C L) (μ : ℝ) (d : ℕ) :
    Presentation r μ (dressed r c f overlap - dressed r c f (partialOverlap d))
      (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * ((1+256*(1023/1024:ℝ)^d)^k - 1)) := by
  have ht := tail_bound r d
  have hh := w.difference (μ:=μ) (overlap_bound r) (partial_bound r d)
    (by rw [add_sub_cancel_left]; exact ht)
  simpa only [one_pow] using hh

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/PairDifference.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {X Y : SourcePolynomial r} {m : ℝ}

theorem finiteTest.sub (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P-Q) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.sub b⟩

theorem integral_sub (m : ℝ) (S : Set r.gaugeConfig) (h : finiteTest r μ P)
    (g : finiteTest r μ Q) :
    testIntegral r m (P-Q) S = testIntegral r m P S - testIntegral r m Q S := by
  exact (eq_sub_iff_add_eq).mpr (by rw [← test_add m S (h.sub g) g,sub_add_cancel])

theorem reflected_sub (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P-Q) = reflected r P - reflected r Q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← reflected_add,sub_add_cancel]

theorem integral_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖testIntegral r m P S - testIntegral r m Q S‖ ≤ testNorm r μ (P-Q) := by
  rw [← integral_sub m S h g]
  exact (test_total hp ht hm S (h.sub g)).2.2

theorem pair_split (m : ℝ) (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (u : finiteTest r μ X) (v : finiteTest r μ Y) :
    timePair r m P Q - timePair r m X Y =
      timePair r m (P-X) Q + timePair r m X (Q-Y) := by
  unfold timePair
  rw [← integral_sub m _ ((reflected_finite h).mul g) ((reflected_finite u).mul v),
    ← test_add m _ ((reflected_finite (h.sub u)).mul g) ((reflected_finite u).mul (g.sub v)),
    reflected_sub,sub_mul,mul_sub]
  congr 2
  abel

theorem pair_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (u : finiteTest r μ X) (v : finiteTest r μ Y) :
    ‖timePair r m P Q - timePair r m X Y‖ ≤
      testNorm r μ (P-X) * testNorm r μ Q + testNorm r μ X * testNorm r μ (Q-Y) := by
  rw [pair_split m h g u v]
  exact (norm_add_le _ _).trans (add_le_add (pairing_bound hp ht hm (h.sub u) g)
    (pairing_bound hp ht hm u (g.sub v)))

theorem defect_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| ≤
      testNorm r μ (P-Q) * (testNorm r μ P + testNorm r μ Q) := by
  rw [max_comm 0,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [neg_sub_neg,abs_sub_comm,← Complex.sub_re,mul_add,
    mul_comm (testNorm r μ (P-Q)) (testNorm r μ Q)]
  exact (Complex.abs_re_le_norm _).trans (pair_difference hp ht hm h h g g)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressConvergence.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {n : Shape} {k : ℕ}
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}

theorem degreeAtMost.sub {d : ℕ} (h : degreeAtMost r d P) (g : degreeAtMost r d Q) :
    degreeAtMost r d (P-Q) := by
  intro U hu
  change degreeCut _ d (P U - Q U) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (h U hu) (g U hu)

theorem chart_difference {d : ℕ} (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (hd : degreeAtMost r d P) (gd : degreeAtMost r d Q) :
    testNorm r μ (chart r z P - chart r z Q) ≤
      contactCost μ d * testNorm r μ (P-Q) := by
  have he : chart r z (P-Q) = chart r z P - chart r z Q := by
    funext U
    exact (wick r.geometry.n z).map_sub (P U) (Q U)
  rw [← he]
  exact (chart_continuous_degree hp z hz (h.sub g) (hd.sub gd)).2

theorem dressed_chart_error (w : WordBounds r c f C L) (hp : 0 < μ) (d : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    testNorm r μ (chart r z (dressed r c f overlap) -
      chart r z (dressed r c f (partialOverlap d))) ≤
    contactCost μ k * (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * ((1+256*(1023/1024:ℝ)^d)^k - 1)) := by
  have hd (A) : degreeAtMost r k (dressed r c f A) := word_degree _ _ le_rfl
  exact (chart_difference hp z hz ⟨_,w.dress (overlap_bound r)⟩
    ⟨_,w.dress (partial_bound r d)⟩ (hd _) (hd _)).trans
    (mul_le_mul_of_nonneg_left (presentation_bounds (dress_error w μ d))
      (cost_nonneg hp.le k))

theorem dress_uniform (k : ℕ) (C : ℝ) (L : Fin k → ℝ) (hp : 0 < μ) (ht : μ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
      ∀ (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ),
      WordBounds r c f C L →
      let P := dressed r c f overlap
      let Q := dressed r c f (partialOverlap d)
      testNorm r μ (P-Q) < ε ∧
      (∀ S : Set r.gaugeConfig, ‖testIntegral r m P S - testIntegral r m Q S‖ < ε) ∧
      (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z P - chart r z Q) < ε) ∧
      ‖timePair r m P P - timePair r m Q Q‖ < ε ∧
      |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| < ε := by
  let b := C * (Real.sqrt μ⁻¹)^k * ∏ j, L j
  let u := fun d : ℕ => (1 + 256*(1023/1024:ℝ)^d)^k
  have hu : Tendsto u atTop (𝓝 1) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1023/1024:ℝ))
      (by norm_num) (by norm_num)
    simpa only [mul_zero,add_zero,one_pow] using
      (tendsto_const_nhds (x:=(1:ℝ)) |>.add (hh.const_mul 256)).pow k
  have ha : Tendsto (fun d => b*(u d-1)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (hu.sub_const 1).const_mul b
  have hc : Tendsto (fun d => contactCost μ k * (b*(u d-1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (contactCost μ k)
  have hv : Tendsto (fun d => b*(u d-1)*(b+b*u d)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul ((hu.const_mul b).const_add b)
  obtain ⟨d₀,hd⟩ := eventually_atTop.1 (((ha.eventually (gt_mem_nhds hε)).and
    (hc.eventually (gt_mem_nhds hε))).and (hv.eventually (gt_mem_nhds hε)))
  refine ⟨d₀,fun d h r m hm c f w => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hd d h
  let P := dressed r c f overlap
  let Q := dressed r c f (partialOverlap d)
  have p : Presentation r μ P b := by
    simpa only [one_pow,mul_one] using w.dress (μ:=μ) (overlap_bound r)
  have q : Presentation r μ Q (b*u d) := w.dress (partial_bound r d)
  have fp : finiteTest r μ P := ⟨_,p⟩
  have fq : finiteTest r μ Q := ⟨_,q⟩
  have e : testNorm r μ (P-Q) ≤ b*(u d-1) := presentation_bounds (dress_error w μ d)
  have h₄ : testNorm r μ (P-Q) * (testNorm r μ P + testNorm r μ Q) < ε :=
    lt_of_le_of_lt (mul_le_mul e (add_le_add (presentation_bounds p) (presentation_bounds q))
      (add_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _)) ((test_nonneg _ _ _).trans e)) h₃
  refine ⟨lt_of_le_of_lt e h₁,fun S => lt_of_le_of_lt
    ((integral_difference hp ht hm S fp fq).trans e) h₁,fun z hz =>
    lt_of_le_of_lt (dressed_chart_error w hp d z hz) h₂,?_,
    lt_of_le_of_lt (defect_difference hp ht hm fp fq) h₄⟩
  rw [mul_add,mul_comm (testNorm r μ (P-Q)) (testNorm r μ Q)] at h₄
  exact lt_of_le_of_lt (pair_difference hp ht hm fp fp fq fq) h₄

end Thermal.Su2Construction
end
end
