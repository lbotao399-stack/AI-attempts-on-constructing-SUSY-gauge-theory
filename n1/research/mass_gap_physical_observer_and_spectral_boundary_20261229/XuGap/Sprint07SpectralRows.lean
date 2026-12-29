import XuGap.Sprint07OptimalDual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith

/-!
Finite spectral rows over the real or complex numbers. Both cutoffs are in
squared-energy units. The closed buffer [τ, μ] includes the threshold atom.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap
open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  (b : OrthonormalBasis ι 𝕜 E) (e : ι → ℝ) (τ μ : ℝ)

/-- Diagonal analysis in the given orthonormal frame. -/
def rows (f : ι → ℝ) : E →ₗ[𝕜] EuclideanSpace 𝕜 ι where
  toFun x := fun i => (f i : 𝕜) * b.repr x i
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [mul_add]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp [mul_left_comm]

theorem rows_norm (f : ι → ℝ) (x : E) :
    ‖rows b f x‖ ^ 2 = ∑ i, (f i)^2 * ‖b.repr x i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(f i : 𝕜) * b.repr x i‖ ^ 2 = _
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

theorem parseval (x : E) : ∑ i, ‖b.repr x i‖^2 = ‖x‖^2 := by
  rw [← PiLp.norm_sq_eq_of_L2, b.repr.norm_map]

variable [FiniteDimensional 𝕜 E]

theorem adjoint_rows (f : ι → ℝ) (w : EuclideanSpace 𝕜 ι) (i : ι) :
    b.repr (adjoint (rows b f) w) i = (f i : 𝕜) * w i := by
  classical
  have hi : rows b f (b i) = EuclideanSpace.single i (f i : 𝕜) := by
    apply PiLp.ext
    intro j
    change (f j : 𝕜) * b.repr (b i) j = _
    by_cases h : j = i <;> simp [b.repr_self, EuclideanSpace.single_apply, h]
  rw [b.repr_apply_apply, adjoint_inner_right, hi, EuclideanSpace.inner_single_left,
    RCLike.conj_ofReal, mul_comm]

/-- These functions use the actual eigenvalues, including multiplicities. -/
def loss (i : ι) : ℝ := Real.sqrt (τ - e i)

def gain (i : ι) : ℝ := if μ < e i then Real.sqrt (e i - τ) else 0

/-- The physical row must reproduce the weighted low direction and vanish
on equality and the entire buffer. No condition outside that window. -/
def Matches (w : EuclideanSpace 𝕜 ι) (z : E) : Prop :=
  ∀ i, e i ≤ μ → b.repr z i = (loss e τ i : 𝕜) * w i

/-- Inverse-gap cost on the strictly higher part of the same row. -/
def mass (z : E) : ℝ :=
  ∑ i, if μ < e i then ‖b.repr z i‖^2 / (e i - τ) else 0

/-- The minimum-cost high vector of a matched row. -/
def residual (z : E) : EuclideanSpace 𝕜 ι :=
  fun i => if μ < e i then -(b.repr z i) / (Real.sqrt (e i - τ) : 𝕜) else 0

omit [FiniteDimensional 𝕜 E] in
theorem residual_norm (hτ : τ ≤ μ) (z : E) :
    ‖residual b e τ μ z‖^2 = mass b e τ μ z := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : μ < e i
  · have hp := sub_pos.mpr (hτ.trans_lt hi)
    simp only [residual, if_pos hi, norm_div, norm_neg, RCLike.norm_ofReal, div_pow,
      sq_abs, Real.sq_sqrt hp.le]
  · simp [residual, hi]

theorem matched_lift (hτ : τ ≤ μ) (w : EuclideanSpace 𝕜 ι) (z : E)
    (hz : Matches b e τ μ w z) :
    adjoint (rows b (loss e τ)) w =
      z + adjoint (rows b (gain e τ μ)) (residual b e τ μ z) := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [map_add, PiLp.add_apply, adjoint_rows, adjoint_rows]
  by_cases hi : μ < e i
  · have hp := sub_pos.mpr (hτ.trans_lt hi)
    have hn : (Real.sqrt (e i - τ) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    simp only [loss, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hτ.trans hi.le)),
      gain, residual, if_pos hi, RCLike.ofReal_zero, zero_mul, mul_div_cancel₀ _ hn,
      add_neg_cancel]
  · simp [gain, hi, hz i (le_of_not_gt hi)]

theorem lift_matched (hτ : τ ≤ μ) (w v : EuclideanSpace 𝕜 ι) (z : E)
    (hz : adjoint (rows b (loss e τ)) w = z + adjoint (rows b (gain e τ μ)) v) :
    Matches b e τ μ w z ∧ mass b e τ μ z ≤ ‖v‖^2 := by
  have eqn (i) : (loss e τ i : 𝕜) * w i = b.repr z i + (gain e τ μ i : 𝕜) * v i := by
    rw [← adjoint_rows b (loss e τ) w i, hz, map_add, PiLp.add_apply, adjoint_rows]
  constructor
  · intro i hi
    simpa [gain, not_lt.mpr hi] using (eqn i).symm
  · rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : μ < e i
    · have hp := sub_pos.mpr (hτ.trans_lt hi)
      have eqi := eqn i
      simp only [loss, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hτ.trans hi.le)),
        gain, if_pos hi, RCLike.ofReal_zero, zero_mul] at eqi
      have he := eq_neg_of_add_eq_zero_left eqi.symm
      rw [if_pos hi, he, norm_neg, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs,
        Real.sq_sqrt hp.le, mul_comm, mul_div_cancel_right₀ _ hp.ne']
    · rw [if_neg hi]
      exact sq_nonneg _

end XuGap.Sprint07

#print axioms XuGap.Sprint07.rows
#print axioms XuGap.Sprint07.rows_norm
#print axioms XuGap.Sprint07.parseval
#print axioms XuGap.Sprint07.adjoint_rows
#print axioms XuGap.Sprint07.loss
#print axioms XuGap.Sprint07.gain
#print axioms XuGap.Sprint07.Matches
#print axioms XuGap.Sprint07.mass
#print axioms XuGap.Sprint07.residual
#print axioms XuGap.Sprint07.residual_norm
#print axioms XuGap.Sprint07.matched_lift
#print axioms XuGap.Sprint07.lift_matched
