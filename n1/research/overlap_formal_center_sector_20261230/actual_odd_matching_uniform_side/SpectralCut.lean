import PlaneWeyl

/-! Removing one coordinate bounds all eigenvalues after the least.
All bounds count multiplicity. -/
set_option autoImplicit false
noncomputable section
open YM.CF Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux.Harper

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_eigen (U : UNI I) (d : I → ℝ) (i : I) :
    spectral U d *ᵥ U.val.col i = (d i : ℂ) • U.val.col i := by
  have e : spectral U d * U.val = U.val * diagonal (fun j => (d j : ℂ)) := by
    rw [spectral,twist_formula,mul_assoc,U.property.1,mul_one]
  ext j
  change (spectral U d * U.val) j i = (d i:ℂ) * U.val j i
  rw [e,mul_diagonal,mul_comm]

theorem cut_gram (U : UNI I) (i j : I) :
    star (U.val.col i) ⬝ᵥ U.val.col j = if i = j then 1 else 0 := by
  change (star U.val * U.val) i j = _
  rw [U.property.1,Matrix.one_apply]

theorem cut_column (U : UNI I) (i : I) :
    Matrix.vecMulVec (U.val.col i) (star (U.val.col i)) =
      spectral U (fun j => if j = i then 1 else 0) := by
  ext j k
  rw [spectral,twist_formula,Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mul_diagonal,Matrix.star_apply,Matrix.vecMulVec,Matrix.col]
  · intro x _ ne
    simp [Matrix.mul_diagonal,ne]
  simp

theorem puncture_second (U : UNI I) (d : I → ℝ) (b : ℝ) (k i j : I)
    (ne : i ≠ j) (le : d i ≤ d j)
    (cut : ∀ u : I → ℂ, u k = 0 →
      b * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ spectral U d *ᵥ u).re) :
    b ≤ d j := by
  by_contra! lt
  have low : d i < b := le.trans_lt lt
  have ni : U.val.col i k ≠ 0 := by
    intro z
    have t := cut _ z
    rw [cut_eigen,dotProduct_smul,cut_gram,if_pos rfl,Complex.one_re,smul_eq_mul,mul_one,
      mul_one,Complex.ofReal_re] at t
    exact low.not_ge t
  let a := U.val.col j k / U.val.col i k
  let v := U.val.col j - a • U.val.col i
  have vz : v k = 0 := by
    rw [show v k = U.val.col j k - a * U.val.col i k from rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ni).symm
  have along (x y : ℂ) :
      (star v ⬝ᵥ (x • U.val.col j - (a*y) • U.val.col i)).re =
        x.re + ‖a‖^2 * y.re := by
    have e : star v ⬝ᵥ (x • U.val.col j - (a*y) • U.val.col i) =
        x + (a * star a)*y := by
      simp only [v,star_sub,star_smul,sub_dotProduct,dotProduct_sub,
        dotProduct_smul,smul_dotProduct,smul_eq_mul,cut_gram,if_true,if_neg ne,if_neg ne.symm]
      ring
    rw [e,Complex.star_def,Complex.mul_conj,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sq_norm]
  have length : (star v ⬝ᵥ v).re = 1 + ‖a‖^2 := by
    simpa only [one_smul,mul_one,Complex.one_re] using along 1 1
  have eig : spectral U d *ᵥ v =
      (d j:ℂ) • U.val.col j - (a*(d i:ℂ)) • U.val.col i := by
    rw [show v = U.val.col j - a • U.val.col i by rfl,Matrix.mulVec_sub,
      Matrix.mulVec_smul,cut_eigen,cut_eigen,smul_smul]
  have t := cut _ vz
  rw [length,eig,along,Complex.ofReal_re,Complex.ofReal_re] at t
  linarith only [t,lt,mul_le_mul_of_nonneg_left low.le (sq_nonneg ‖a‖)]

theorem spectral_cut (A : Op I) (sa : IsSelfAdjoint A) (a b : ℝ) (k : I)
    (base : ∀ u : I → ℂ, a * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ A *ᵥ u).re)
    (cut : ∀ u : I → ℂ, u k = 0 → b * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ A *ᵥ u).re) :
    ∃ (g : I → ℂ) (μ : ℝ), star g ⬝ᵥ g = 1 ∧
      A *ᵥ g = (μ:ℂ) • g ∧ a ≤ μ ∧ μ • (1:Op I) ≤ A ∧
      b • (1:Op I) - (b-a) • vecMulVec g (star g) ≤ A := by
  obtain ⟨U,d,rfl⟩ := spectral_exists A sa
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ d ⟨k,Finset.mem_univ k⟩
  have min (j : I) : d i ≤ d j := least j (Finset.mem_univ _)
  have lo := base (U.val.col i)
  rw [cut_eigen,dotProduct_smul,cut_gram,if_pos rfl,Complex.one_re,smul_eq_mul,mul_one,
    mul_one,Complex.ofReal_re] at lo
  refine ⟨U.val.col i,d i,(cut_gram U i i).trans (if_pos rfl),cut_eigen U d i,lo,?_,?_⟩
  · rw [← spectral_one U,spectral_smul,spectral_le]
    intro j
    change d i * 1 ≤ d j
    rw [mul_one]
    exact min j
  rw [cut_column,← spectral_one U,spectral_smul,spectral_smul,spectral_sub,spectral_le]
  intro j
  change b * 1 - (b-a) * (if j = i then 1 else 0) ≤ d j
  by_cases e : j = i
  · rw [if_pos e,e]
    linarith only [lo]
  rw [if_neg e,mul_zero,sub_zero,mul_one]
  exact puncture_second U d b k i j (Ne.symm e) (min j) cut

#print axioms cut_eigen
#print axioms cut_gram
#print axioms cut_column
#print axioms puncture_second
#print axioms spectral_cut
end Actual1655.EvenFlux.Harper
