import ActualAuthorPairConditionalHaarFubini432

/-! Literal entire actual StepData noise, two distinct physical stored
bond coordinates split off by the original finite product Haar.
Unlike the compiled separable moment client, the test may depend
jointly on both selected residual halves. Unused coordinates integrate
once to one under their actual predictor translates. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson
open scoped BigOperators

variable {c f : Side} {G : Gauge} (S : StepData c f)
abbrev ActualAuthorEdge432 (c : Side) := Edge (Site c)
abbrev ActualAuthorPairIndex432 {c : Side} (e e' : ActualAuthorEdge432 c) :=
  {i : ActualAuthorEdge432 c // i = e ∨ i = e'}

def actualAuthorPairIndexEquiv432 (e e' : ActualAuthorEdge432 c) (hne : e ≠ e') :
    Fin 2 ≃ ActualAuthorPairIndex432 e e' where
  toFun i := if i = 0 then ⟨e,Or.inl rfl⟩ else ⟨e',Or.inr rfl⟩
  invFun i := if i.val = e then 0 else 1
  left_inv i := by
    fin_cases i <;> simp [hne,Ne.symm hne]
  right_inv i := by
    rcases i with ⟨i,hi⟩
    rcases hi with rfl|rfl <;> simp [hne,Ne.symm hne]

/-- Exact normalization of an actual unused translated raw noise link. -/
theorem actualAuthorUnusedNoiseIntegral432 (β : ℝ) (Q : G.El) :
    (∫ z : G.El, actualAuthorResidualDensity432 S β (z*Q⁻¹) ∂G.probHaar) = 1 := by
  rw [(measurePreserving_mul_right G.probHaar Q⁻¹).integral_comp
    ((Homeomorph.mulRight Q⁻¹).measurableEmbedding)
    (actualAuthorResidualDensity432 S β)]
  simpa [actualAuthorResidualMoment432,actualAuthorResidualDensity432] using
    actualAuthorResidualMomentOne432 (G:=G) S β

/-- Split off both true stored half-link coordinates, retaining their
joint test and the original Q on every physical bond. -/
theorem actualAuthorTwoBondPhysicalJointIntegral432
    (β : ℝ) (Q : Config G c) (e e' : ActualAuthorEdge432 c) (hne : e ≠ e')
    (A : G.El → G.El → ℝ) :
    (∫ V : Config G c, S.noise β Q V *
      A (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹) ∂prior G c) =
    ∫ z : G.El × G.El,
      actualAuthorResidualDensity432 S β (z.1*(Q e)⁻¹) *
      actualAuthorResidualDensity432 S β (z.2*(Q e')⁻¹) *
      A (z.1*(Q e)⁻¹) (z.2*(Q e')⁻¹)
      ∂(G.probHaar.prod G.probHaar) := by
  classical
  let p : ActualAuthorEdge432 c → Prop := fun i => i = e ∨ i = e'
  let P := ActualAuthorPairIndex432 e e'
  let R := {i : ActualAuthorEdge432 c // ¬p i}
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ActualAuthorEdge432 c => G.El) p
  let J : P → G.El → ℝ :=
    fun i z => actualAuthorResidualDensity432 S β (z*(Q i.val)⁻¹)
  let D : R → G.El → ℝ :=
    fun i z => actualAuthorResidualDensity432 S β (z*(Q i.val)⁻¹)
  let F : (P → G.El) → ℝ := fun x =>
    (∏ i : P,J i (x i)) *
      A (x ⟨e,Or.inl rfl⟩*(Q e)⁻¹) (x ⟨e',Or.inr rfl⟩*(Q e')⁻¹)
  let H : (R → G.El) → ℝ := fun x => ∏ i : R,D i (x i)
  have hE := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ActualAuthorEdge432 c => G.probHaar) p
  have hsplit (V : Config G c) :
      S.noise β Q V * A (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹) =
        F (E V).1 * H (E V).2 := by
    unfold StepData.noise F H J D E actualAuthorResidualDensity432
    rw [← Fintype.prod_subtype_mul_prod_subtype p
      (fun i => (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i*(Q i)⁻¹))]
    change ((∏ i : P, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i.val*(Q i.val)⁻¹)) *
      (∏ i : R, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i.val*(Q i.val)⁻¹))) *
      A (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹) =
      ((∏ i : P, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i.val*(Q i.val)⁻¹)) *
      A (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹)) *
      (∏ i : R, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i.val*(Q i.val)⁻¹))
    ring
  have hH : (∫ x : R → G.El, H x ∂Measure.pi (fun _ : R => G.probHaar)) = 1 := by
    unfold H D
    rw [integral_fintype_prod_eq_prod (fun i : R => fun z : G.El => actualAuthorResidualDensity432 S β (z*(Q i.val)⁻¹))]
    apply Finset.prod_eq_one
    intro i _
    exact actualAuthorUnusedNoiseIntegral432 S β (Q i.val)
  have hmain :
      (∫ V : Config G c, S.noise β Q V *
        A (V e*(Q e)⁻¹) (V e'*(Q e')⁻¹) ∂prior G c) =
      ∫ x : P → G.El, F x ∂Measure.pi (fun _ : P => G.probHaar) := by
    simp_rw [hsplit]
    change (∫ V, (fun y : (P → G.El) × (R → G.El) =>
      F y.1 * H y.2) (E V) ∂prior G c) = _
    rw [show prior G c = Measure.pi (fun _ : ActualAuthorEdge432 c => G.probHaar) from rfl]
    rw [hE.integral_comp' (fun y : (P → G.El) × (R → G.El) => F y.1 * H y.2)]
    rw [integral_prod_mul, hH, mul_one]
  rw [hmain]
  let e2 : Fin 2 ≃ P := actualAuthorPairIndexEquiv432 e e' hne
  let H2 := MeasurableEquiv.piCongrLeft (fun _ : P => G.El) e2
  have h2 := measurePreserving_piCongrLeft (fun _ : P => G.probHaar) e2
  let K : G.El × G.El → ℝ := fun z =>
    actualAuthorResidualDensity432 S β (z.1*(Q e)⁻¹) *
      actualAuthorResidualDensity432 S β (z.2*(Q e')⁻¹) *
      A (z.1*(Q e)⁻¹) (z.2*(Q e')⁻¹)
  calc
    _ = ∫ x : Fin 2 → G.El,F (H2 x) ∂Measure.pi (fun _ : Fin 2 => G.probHaar) :=
      (h2.integral_comp' F).symm
    _ = ∫ x : Fin 2 → G.El,K (MeasurableEquiv.finTwoArrow x)
        ∂Measure.pi (fun _ : Fin 2 => G.probHaar) := by
      apply integral_congr_ae
      filter_upwards [] with x
      unfold F J K
      rw [←e2.prod_comp]
      have he0 : e2 0 = (⟨e,Or.inl rfl⟩ : P) := by
        simp [e2,actualAuthorPairIndexEquiv432]
      have he1 : e2 1 = (⟨e',Or.inr rfl⟩ : P) := by
        simp [e2,actualAuthorPairIndexEquiv432]
      have h0 : H2 x ⟨e,Or.inl rfl⟩ = x 0 := by
        rw [←he0]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : P => G.El) e2 x 0
      have h1 : H2 x ⟨e',Or.inr rfl⟩ = x 1 := by
        rw [←he1]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : P => G.El) e2 x 1
      simp [Fin.prod_univ_two,he0,he1,h0,h1]
    _ = ∫ z : G.El × G.El,K z ∂(G.probHaar.prod G.probHaar) :=
      (measurePreserving_finTwoArrow G.probHaar).integral_comp' K

end YM.RG
#print axioms YM.RG.actualAuthorTwoBondPhysicalJointIntegral432
