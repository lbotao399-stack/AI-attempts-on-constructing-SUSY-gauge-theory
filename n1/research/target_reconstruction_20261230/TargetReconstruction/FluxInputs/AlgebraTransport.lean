import TargetReconstruction.FluxInputs.AlgebraGamma
import TargetReconstruction.FluxInputs.AlgebraIntegral

namespace TargetReconstruction.Flux.Algebra
open Matrix Complex MeasureTheory Paper
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {i : Fin k} {f : Space → ℝ}
    {A B : SL2} {R : Rot}

/-- A vector is the sum of its coordinate projections along the four axes. -/
theorem axes (v : Space) : v = ∑ μ, v μ • axis μ := by
  ext ν
  let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) ν
  change v ν = P (∑ μ, v μ • axis μ)
  rw [map_sum]
  simp [P,axis,PiLp.single_apply]

/-- The chain rule resolves a pulled back derivative along the rotated axes. -/
theorem deriv_comp (df : ContDiff ℝ ∞ f) (R : Rot) (p : Space) (ν : Fin 4) :
    (fderiv ℝ (f ∘ R) p (axis ν) : ℂ) =
      ∑ μ, (R (axis ν) μ : ℂ) * (fderiv ℝ f (R p) (axis μ) : ℂ) := by
  have e := ((df.differentiable (by simp) (R p)).hasFDerivAt.comp p
    (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := p))).fderiv
  rw [e]
  change (fderiv ℝ f (R p) (R (axis ν)) : ℂ) = _
  conv_lhs => rw [axes (R (axis ν))]
  simp [map_sum]

/-- Rotating the point and the labels preserves the evaluation in the first slot. -/
theorem rotate_sample (E : Euclidean o G) (hx : Function.Injective x)
    (ha : A.val ∈ unitaryGroup (Fin 2) ℂ) (hb : B.val ∈ unitaryGroup (Fin 2) ℂ)
    (hr : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ)
    (u : Fin k → V) {p : Space} (hp : p ∉ Set.range x) (v : V) :
    sample G x u p v =
      sample G (R ∘ x) (o.rot (A,B) ∘ u) (R p) (o.rot (A,B) v) := by
  rw [sample_eq,sample_eq]
  have e := E.rotation _ A B ha hb (Fin.cons p x) (Fin.cons (R p) (R ∘ x))
    (Fin.cons_injective_of_injective hp hx)
    (by intro n; cases n using Fin.cases <;> simp [hr]) (Fin.cons v u)
  rw [← e]
  congr 1
  funext n
  cases n using Fin.cases <;> simp

variable {K : Fin 2 → Fin 4 → V}

/-- The derivative weights cancel the vector transformation of the current. -/
theorem density_rotate (E : Euclidean o G) (hx : Function.Injective x)
    (ha : A.val ∈ unitaryGroup (Fin 2) ℂ) (hb : B.val ∈ unitaryGroup (Fin 2) ℂ)
    (hr : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ)
    (u : Fin k → V) (df : ContDiff ℝ ∞ f) {p : Space} (hp : p ∉ Set.range x)
    (α : Fin 2) (tr : ∀ μ, ∑ ν, lor A B μ ν • o.rot (A,B) (K α ν) =
      ∑ β, (A⁻¹).val α β • K β μ) :
    density G x u (f ∘ R) (K α) p =
      ∑ β, (A⁻¹).val α β * density G (R ∘ x) (o.rot (A,B) ∘ u) f (K β) (R p) := by
  let L := sample G (R ∘ x) (o.rot (A,B) ∘ u) (R p)
  let d := fun μ => (fderiv ℝ f (R p) (axis μ) : ℂ)
  have el (μ : Fin 4) : ∑ ν, lor A B μ ν * L (o.rot (A,B) (K α ν)) =
      ∑ β, (A⁻¹).val α β * L (K β μ) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (tr μ)
  change ∑ ν, wt ν * ((fderiv ℝ (f ∘ R) p (axis ν) : ℂ) * sample G x u p (K α ν)) =
    ∑ β, (A⁻¹).val α β * ∑ μ, wt μ * (d μ * L (K β μ))
  simp only [deriv_comp df,rotate_sample E hx ha hb hr u hp,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  calc
    _ = wt μ * d μ * ∑ ν, lor A B μ ν * L (o.rot (A,B) (K α ν)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change wt ν * (↑(R (axis ν) μ) * d μ * L (o.rot (A,B) (K α ν))) = _
      linear_combination (d μ * L (o.rot (A,B) (K α ν))) * wt_rot A B R hr μ ν
    _ = _ := by
      rw [el,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Changing variables in the bump integral transfers the spin coefficients to the variation. -/
theorem rotate_hit (E : Euclidean o G) (hx : Function.Injective x)
    (ha : A.val ∈ unitaryGroup (Fin 2) ℂ) (hb : B.val ∈ unitaryGroup (Fin 2) ℂ)
    (hr : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ)
    (u : Fin k → V) (i : Fin k) (α : Fin 2)
    (tr : ∀ μ, ∑ ν, lor A B μ ν • o.rot (A,B) (K α ν) =
      ∑ β, (A⁻¹).val α β • K β μ)
    {δ : Fin 2 → Module.End ℂ V} (b : ∀ β, Bump o G (K β) (δ β)) :
    G k x (hit o (δ α) i u) =
    ∑ β, (A⁻¹).val α β * G k (R ∘ x) (hit o (δ β) i (o.rot (A,B) ∘ u)) := by
  have hy := R.injective.comp hx
  obtain ⟨g,hg⟩ := cut_exists hy i
  let t := o.rot (A,B) ∘ u
  let H := fun β q => (A⁻¹).val α β * density G (R ∘ x) t g (K β) q
  have hi (β) : Integrable (H β) := (density_int E hy hg t (K β)).const_mul _
  have e : ∫ p, density G x u (g ∘ R) (K α) p = ∫ q, ∑ β, H β q := by
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun q => ∑ β, H β q)]
    apply integral_congr_ae
    filter_upwards [(Set.countable_range x).ae_notMem volume] with p hp
    exact density_rotate E hx ha hb hr u hg.smooth hp α tr
  rw [bump_eq E hx (Cut.comp R hg) u (b α),e,integral_finsetSum _ (fun β _ => hi β),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold H
  rw [integral_const_mul,bump_eq E hy hg _ (b β),mul_neg]

end
end TargetReconstruction.Flux.Algebra
