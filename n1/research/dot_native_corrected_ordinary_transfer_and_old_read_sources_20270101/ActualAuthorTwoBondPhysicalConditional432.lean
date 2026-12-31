import ActualAuthorTwoBondPhysicalJoint432

/-! Exact same physical fixed-predictor two-bond conditional formula
for bounded measurable joint tests. This permits literal raw flags
as tests; no continuity of an indicator is required. Unused raw bonds
were integrated out by the actual finite product split. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson Set

variable {c f : Side} {G : Gauge} (S : StepData c f)

theorem actualAuthorResidualDensityBound432 (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : G.El, ‖actualAuthorResidualDensity432 S β z‖ ≤ C := by
  obtain ⟨C,hC⟩ :=
    (isCompact_range (actualAuthorResidualDensityCont432 (G:=G) S β)).bddAbove
  have hle (z : G.El) : actualAuthorResidualDensity432 S β z ≤ C :=
    hC ⟨z,rfl⟩
  refine ⟨C,(actualAuthorResidualDensityPos432 S β (1:G.El)).le.trans (hle 1),?_⟩
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (actualAuthorResidualDensityPos432 S β z).le]
  exact hle z

/-- Only the actual positive density products and the bounded
measurable joint test enter. The four maps below are literal actual
pair coordinate maps in the applications. -/
theorem actualAuthorBoundedPairDensityIntegrable432
    (β : ℝ) (A : G.El → G.El → ℝ) (M : ℝ)
    (hA : Measurable (fun p : G.El × G.El => A p.1 p.2))
    (hM : 0 ≤ M) (hbound : ∀ z w, ‖A z w‖ ≤ M)
    (a b x y : G.El × G.El → G.El)
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun p : G.El × G.El =>
      actualAuthorResidualDensity432 S β (a p) *
      actualAuthorResidualDensity432 S β (b p) * A (x p) (y p))
      (G.probHaar.prod G.probHaar) := by
  obtain ⟨C,hC,hρ⟩ := actualAuthorResidualDensityBound432 (G:=G) S β
  have hm := (actualAuthorResidualDensityCont432 (G:=G) S β).measurable
  have hmA : Measurable (fun p => A (x p) (y p)) :=
    hA.comp (hx.prodMk hy)
  refine Integrable.of_bound
    (((hm.comp ha).mul (hm.comp hb)).mul hmA).aestronglyMeasurable
    (C*C*M) ?_
  filter_upwards [] with p
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul (hρ _) (hρ _) (norm_nonneg _) hC)
    (hbound _ _) (norm_nonneg _) (mul_nonneg hC hC)

theorem actualAuthorTwoBondConditionalIntegral432
    (β : ℝ) (Q : Config G c) (e e' : ActualAuthorEdge432 c) (hne : e ≠ e')
    (A : G.El → G.El → ℝ) (M : ℝ)
    (hA : Measurable (fun p : G.El × G.El => A p.1 p.2))
    (hM : 0 ≤ M) (hbound : ∀ z w, ‖A z w‖ ≤ M) :
    (∫ V : Config G c, S.noise β Q V *
      A (V e*(Q e)⁻¹) (V e*V e'*(Q e*Q e')⁻¹) ∂prior G c) =
    ∫ w : G.El, actualAuthorPairMarginalDensity432 S β (Q e) w *
      (∫ z : G.El, actualAuthorPairFiberDensity432 S β (Q e) w z * A z w
        ∂G.probHaar) ∂G.probHaar := by
  let B : G.El → G.El → ℝ := fun z b => A z (z*(Q e*b*(Q e)⁻¹))
  have hraw : Integrable
      (fun p : G.El × G.El =>
        actualAuthorResidualDensity432 S β (p.1*(Q e)⁻¹) *
        actualAuthorResidualDensity432 S β (p.2*(Q e')⁻¹) *
        B (p.1*(Q e)⁻¹) (p.2*(Q e')⁻¹))
      (G.probHaar.prod G.probHaar) := by
    unfold B
    exact actualAuthorBoundedPairDensityIntegrable432 S β A M hA hM hbound
      (fun p=>p.1*(Q e)⁻¹) (fun p=>p.2*(Q e')⁻¹)
      (fun p=>p.1*(Q e)⁻¹)
      (fun p=> (p.1*(Q e)⁻¹)*(Q e*(p.2*(Q e')⁻¹)*(Q e)⁻¹))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hjoint : Integrable
      (fun p : G.El × G.El =>
        actualAuthorPairJointDensity432 S β (Q e) p.1 p.2 * A p.1 p.2)
      (G.probHaar.prod G.probHaar) := by
    unfold actualAuthorPairJointDensity432
    exact actualAuthorBoundedPairDensityIntegrable432 S β A M hA hM hbound
      Prod.fst (fun p=>(Q e)⁻¹*p.1⁻¹*p.2*(Q e)) Prod.fst Prod.snd
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  simp_rw [actualAuthorRetainedTwoLinkResidual432 Q]
  change (∫ V : Config G c, S.noise β Q V *
    B (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹) ∂prior G c)=_
  rw [actualAuthorTwoBondPhysicalJointIntegral432 S β Q e e' hne B,
    integral_prod _ hraw]
  have hInner (z : G.El) :
      (∫ v : G.El, actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β (v*(Q e')⁻¹) *
        B z (v*(Q e')⁻¹) ∂G.probHaar) =
      ∫ b : G.El, actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * B z b ∂G.probHaar :=
    (measurePreserving_mul_right G.probHaar (Q e')⁻¹).integral_comp
      ((Homeomorph.mulRight (Q e')⁻¹).measurableEmbedding)
      (fun b : G.El => actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * B z b)
  simp_rw [hInner]
  have hOuter :
      (∫ v : G.El, ∫ b : G.El,
        actualAuthorResidualDensity432 S β (v*(Q e)⁻¹) *
        actualAuthorResidualDensity432 S β b *
        B (v*(Q e)⁻¹) b ∂G.probHaar ∂G.probHaar) =
      ∫ z : G.El, ∫ b : G.El, actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * B z b ∂G.probHaar ∂G.probHaar :=
    (measurePreserving_mul_right G.probHaar (Q e)⁻¹).integral_comp
      ((Homeomorph.mulRight (Q e)⁻¹).measurableEmbedding)
      (fun z : G.El => ∫ b : G.El, actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * B z b ∂G.probHaar)
  rw [hOuter]
  exact actualAuthorPairConditionalIntegral432 S β (Q e) A hjoint

end YM.RG
#print axioms YM.RG.actualAuthorTwoBondConditionalIntegral432
