import MayerSeries.Products

/-! Total variation after insertion, including any prescribed selection fugacity at least zero. The finite volume is kept explicit. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {loc : I ↪ G}
open ActualPrincipalGramSpectral851 (actualWindow)

omit [Fintype I] [DecidableEq I] in
theorem weighted (u : ℝ) (t : Finset (RatioLabel G I)) :
    u^t.card * charge A O j β g loc K t =
      ∏ q ∈ t, (u * Real.exp (2+8*K)) * ratioPrice A O j β g loc q := by
  simp only [charge,mul_assoc,Finset.prod_mul_distrib,Finset.prod_const]

theorem absolute (a : All A O j β g loc K) {u : ℝ} (hu : 0 ≤ u)
    {h : (I → ℝ) → ℂ}
    (ht : MemLp h (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹)) :
    let ν := originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹
    let F := fun t z => term A O j β g loc t z * h z
    let v := fun t => u^Finset.card t * ∫ z, ‖F t z‖ ∂ν
    (∀ t, Integrable (F t) ν) ∧ Summable v ∧
      (∑' t, v t) ≤ Real.exp ((u * Real.exp (2+8*K)) *
        (Fintype.card I * (1/(2*K)/16))) * (eLpNorm h (4/3) ν).toReal := by
  let ν := originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹
  let F := fun t z => term A O j β g loc t z * h z
  let H := (eLpNorm h (4/3) ν).toReal
  let b := fun q => (u * Real.exp (2+8*K)) * ratioPrice A O j β g loc q
  have p := prices a
  have v := subsets (b:=b) (fun _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (p.1.mul_left _)
  have w := fun t => insert_bound (valued a t).1 (valued a t).2 (nonnegative t) ht
  have nn (t) : 0 ≤ u^Finset.card t * ∫ z, ‖F t z‖ ∂ν :=
    mul_nonneg (pow_nonneg hu _) (integral_nonneg fun _ => norm_nonneg _)
  have le (t) : u^Finset.card t * (∫ z, ‖F t z‖ ∂ν) ≤ (∏ q ∈ t, b q) * H := by
    refine (mul_le_mul_of_nonneg_left (w t).2 (pow_nonneg hu _)).trans_eq ?_
    rw [← mul_assoc,weighted]
  have s := Summable.of_nonneg_of_le nn le (v.1.mul_right H)
  refine ⟨fun t => (w t).1,s,(s.tsum_le_tsum le (v.1.mul_right H)).trans ?_⟩
  rw [tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  refine v.2.trans (Real.exp_le_exp.mpr ?_)
  unfold b
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left p.2 (by positivity)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.weighted
#print axioms XuGap.MayerSeries.absolute
