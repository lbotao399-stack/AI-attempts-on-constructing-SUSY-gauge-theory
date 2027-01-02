import FieldOrdered
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Smooth superpositions of normalized translates

All normalized differences of a fixed smooth test in a fixed direction
are bounded at each derivative order. Summing them with arbitrary
absolutely summable coefficients gives a smooth function. This supplies
a Banach space of probes for uniform boundedness, using only ordinary
normed-space Banach-Steinhaus.
-/
namespace Paper.Reflection
open Filter
open scoped SchwartzMap ContDiff Topology lp
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : 𝓢(E,ℂ)) (v : E) (a : ℕ → ℝ)

def shiftDifference (n : ℕ) (y : E) : ℂ :=
  (a n : ℂ)⁻¹ • (F (y + a n • v) - F y)

theorem shiftDifference_smooth (n : ℕ) : ContDiff ℝ ∞ (shiftDifference F v a n) :=
  ((F.smooth'.comp (contDiff_id.add contDiff_const)).sub F.smooth').const_smul _

theorem shiftDifference_derivative (n k : ℕ) (y : E) :
    iteratedFDeriv ℝ k (shiftDifference F v a n) y =
      (a n : ℂ)⁻¹ • (iteratedFDeriv ℝ k F (y + a n • v) - iteratedFDeriv ℝ k F y) := by
  have h₁ : ContDiff ℝ k (fun x => F (x + a n • v)) :=
    (F.smooth k).comp (contDiff_id.add contDiff_const)
  have h₂ : ContDiff ℝ k F := F.smooth k
  unfold shiftDifference
  rw [iteratedFDeriv_const_smul_apply' (h₁.sub h₂).contDiffAt]
  change _ • iteratedFDeriv ℝ k ((fun x => F (x + a n • v)) - ⇑F) y = _
  rw [iteratedFDeriv_sub_apply h₁.contDiffAt h₂.contDiffAt,iteratedFDeriv_comp_add_right]

theorem shiftDifference_bound (k : ℕ) :
    ∃ C : ℝ, ∀ n y, ‖iteratedFDeriv ℝ k (shiftDifference F v a n) y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := F.decay 0 (k+1)
  refine ⟨C * ‖v‖,?_⟩
  intro n y
  have ht : Differentiable ℝ (iteratedFDeriv ℝ k F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top k)
  have hb : ∀ z ∈ Set.univ, ‖fderiv ℝ (iteratedFDeriv ℝ k F) z‖ ≤ C := by
    intro z _
    rw [norm_fderiv_iteratedFDeriv]
    simpa using h z
  have he := (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun z _ => ht z) hb (Set.mem_univ y) (Set.mem_univ (y + a n • v))
  rw [add_sub_cancel_left,norm_smul] at he
  rw [shiftDifference_derivative,norm_smul,norm_inv,Complex.norm_real]
  by_cases hz : a n = 0
  · rw [hz,norm_zero,inv_zero,zero_mul]
    positivity
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz)]
  exact he.trans_eq (by ring)

theorem shiftDifference_bound_zero :
    ∃ C : ℝ, ∀ n y, ‖shiftDifference F v a n y‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using shiftDifference_bound F v a 0

theorem shiftDifference_summable (z : ℓ¹(ℕ,ℂ)) (y : E) :
    Summable fun n => z n • shiftDifference F v a n y := by
  obtain ⟨C,h⟩ := shiftDifference_bound_zero F v a
  have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
  refine .of_norm_bounded (hz.mul_right C) fun n => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h n y) (norm_nonneg _)

def shiftEvaluation (y : E) : ℓ¹(ℕ,ℂ) →L[ℂ] ℂ :=
  let C := (shiftDifference_bound_zero F v a).choose
  LinearMap.mkContinuous
    { toFun := fun z => ∑' n, z n • shiftDifference F v a n y
      map_add' := by
        intro z w
        simp only [lp.coeFn_add,Pi.add_apply,add_smul]
        exact (shiftDifference_summable F v a z y).tsum_add
          (shiftDifference_summable F v a w y)
      map_smul' := by
        intro c z
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
        exact (shiftDifference_summable F v a z y).tsum_const_smul c }
    C (by
      intro z
      have h : ∀ n y, ‖shiftDifference F v a n y‖ ≤ C :=
        (shiftDifference_bound_zero F v a).choose_spec
      have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
      have hs : (∑' n, ‖z n‖) = ‖z‖ := by simp [lp.norm_eq_tsum_rpow]
      change ‖∑' n, z n • shiftDifference F v a n y‖ ≤ _
      refine (norm_tsum_le_tsum_norm (shiftDifference_summable F v a z y).norm).trans ?_
      rw [← hs,← tsum_mul_left]
      refine ((shiftDifference_summable F v a z y).norm.tsum_le_tsum ?_ (hz.mul_left C))
      intro n
      rw [norm_smul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (h n y) (norm_nonneg _))

theorem shiftEvaluation_single (n : ℕ) (y : E) :
    shiftEvaluation F v a y (lp.single 1 n 1) = shiftDifference F v a n y := by
  change (∑' i, lp.single (E:=fun _ : ℕ => ℂ) 1 n 1 i • shiftDifference F v a i y) = _
  rw [tsum_eq_single n,lp.single_apply_self,one_smul]
  intro i hi
  rw [lp.single_apply_ne _ _ _ hi,zero_smul]

theorem shiftEvaluation_smooth (z : ℓ¹(ℕ,ℂ)) :
    ContDiff ℝ ∞ (fun y => shiftEvaluation F v a y z) := by
  choose C h using shiftDifference_bound F v a
  have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
  refine contDiff_tsum (f:=fun n y => z n • shiftDifference F v a n y)
    (v:=fun k n => ‖z n‖ * C k) (fun n => (shiftDifference_smooth F v a n).const_smul _)
    (fun k _ => hz.mul_right _) ?_
  intro k n y _
  have ht : ContDiff ℝ k (shiftDifference F v a n) :=
    (shiftDifference_smooth F v a n).of_le (mod_cast (ENat.coe_lt_top k).le)
  rw [iteratedFDeriv_const_smul_apply' ht.contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (h k n y) (norm_nonneg _)

theorem shiftEvaluation_tsupport {K : Set E} (hc : IsCompact K)
    (h0 : Function.support F ⊆ K)
    (hs : ∀ n, Function.support (fun y => F (y + a n • v)) ⊆ K)
    (z : ℓ¹(ℕ,ℂ)) :
    tsupport (fun y => shiftEvaluation F v a y z) ⊆ K := by
  refine closure_minimal ?_ hc.isClosed
  intro y hy
  by_contra h
  apply hy
  change (∑' n, z n • shiftDifference F v a n y) = 0
  have he : F y = 0 := by_contra fun h' => h (h0 h')
  have ht (n : ℕ) : F (y + a n • v) = 0 := by_contra fun h' => h (hs n h')
  simp [shiftDifference,he,ht]

end
end Paper.Reflection
