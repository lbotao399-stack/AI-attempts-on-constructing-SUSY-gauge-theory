import XuGap.CompressedPair

/-!
# Compression of a nonnegative profile in a common frame of zero modes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι X K : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {μ : Measure X} {E : X → (ι → ℂ) →ₗ[ℂ] K} {f : X → ℝ}

/-- E is the frame evaluated at a site. The same formula covers
finite sums and sections on the torus of side one. -/
def profileMatrix (μ : Measure X) (E : X → (ι → ℂ) →ₗ[ℂ] K)
    (f : X → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ z, (f z:ℂ) * ⟪E z (Pi.single i 1), E z (Pi.single j 1)⟫_ℂ ∂μ

omit [Fintype ι] in
theorem profile_hermitian : (profileMatrix μ E f).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [profileMatrix,of_apply,Complex.star_def,← integral_conj,map_mul,
    Complex.conj_ofReal,inner_conj_symm]

theorem kernel_columns (T : (ι → ℂ) →ₗ[ℂ] K) (x : ι → ℂ) :
    T x = ∑ i, x i • T (Pi.single i 1) := by
  rw [← Finset.univ_sum_single x,map_sum]
  simp only [Finset.univ_sum_single]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]

structure KernelProfile (μ : Measure X) (E : X → (ι → ℂ) →ₗ[ℂ] K) (f : X → ℝ) : Prop where
  sign : ∀ z, 0 ≤ f z
  finite : ∀ x y, Integrable (fun z => (f z:ℂ) * ⟪E z x, E z y⟫_ℂ) μ

variable (D : KernelProfile μ E f)

include D in
theorem KernelProfile.form (x y : ι → ℂ) :
    star x ⬝ᵥ (profileMatrix μ E f) *ᵥ y =
      ∫ z, (f z:ℂ) * ⟪E z x, E z y⟫_ℂ ∂μ := by
  simp only [kernel_columns (x := x),sum_inner,inner_smul_left]
  simp only [kernel_columns (x := y),inner_sum,inner_smul_right,Finset.mul_sum]
  have hj (i j : ι) : Integrable (fun z => (f z:ℂ) * (conj (x i) *
      (y j * ⟪E z (Pi.single i 1), E z (Pi.single j 1)⟫_ℂ))) μ := by
    convert (D.finite (Pi.single i 1) (Pi.single j 1)).const_mul (conj (x i)*y j) using 1
    ext z
    ring
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hj i j))]
  simp only [dotProduct,mulVec,Finset.mul_sum,profileMatrix,of_apply,Pi.star_apply,Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hj i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

include D in
theorem KernelProfile.norm_sq (x : ι → ℂ) :
    star x ⬝ᵥ (profileMatrix μ E f) *ᵥ x =
      ((∫ z, f z * ‖E z x‖^2 ∂μ : ℝ) : ℂ) := by
  rw [D.form,← integral_complex_ofReal]
  simp only [inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.coe_algebraMap]

include D in
theorem KernelProfile.nonnegative : (profileMatrix μ E f).PosSemidef := by
  refine ⟨profile_hermitian,fun x => ?_⟩
  rw [D.norm_sq,Complex.zero_le_real]
  exact integral_nonneg fun z => mul_nonneg (D.sign z) (sq_nonneg _)


#print axioms XuGap.profile_hermitian
#print axioms XuGap.kernel_columns
#print axioms XuGap.KernelProfile.form
#print axioms XuGap.KernelProfile.norm_sq
#print axioms XuGap.KernelProfile.nonnegative

end XuGap
