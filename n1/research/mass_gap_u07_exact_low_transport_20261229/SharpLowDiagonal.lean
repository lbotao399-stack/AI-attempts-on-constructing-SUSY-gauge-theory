import XuGap.Sprint07SpectralRows

/-!
# A real multiplier on the whole input space

It acts by the same scalar on the entire eigenspace, with
no convention at a tie other than the value of the function.
-/

noncomputable section
open LinearMap XuGap.Sprint07
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (f : ℝ → ℝ)

def multiplier : E →ₗ[ℂ] E :=
  b.repr.symm.toLinearEquiv.toLinearMap.comp (rows b (f ∘ e))

theorem coordinate (v : E) (i : ι) :
    b.repr (multiplier b e f v) i = (f (e i) : ℂ) * b.repr v i := by
  change b.repr (b.repr.symm (rows b (f ∘ e) v)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem multiplier_square (v : E) :
    ‖multiplier b e f v‖^2 = ∑ i, f (e i)^2 * ‖b.repr v i‖^2 := by
  change ‖b.repr.symm (rows b (f ∘ e) v)‖^2 = _
  rw [b.repr.symm.norm_map,rows_norm]
  rfl

theorem multiplier_bound (h : ∀ t, (f t)^2 ≤ 1) (v : E) :
    ‖multiplier b e f v‖^2 ≤ ‖v‖^2 := by
  rw [multiplier_square,← parseval b v]
  apply Finset.sum_le_sum
  intro i _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (h (e i)) (sq_nonneg ‖b.repr v i‖)

variable {A : E →ₗ[ℂ] E} (ha : A.IsSymmetric)
    (he : ∀ i, A (b i) = (e i : ℂ) • b i)

include ha he in
theorem eigenspace {v : E} {r : ℝ} (hv : A v = (r : ℂ) • v) :
    multiplier b e f v = (f r : ℂ) • v := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [coordinate,map_smul,PiLp.smul_apply,smul_eq_mul]
  by_cases h : e i = r
  · rw [h]
  · have hs := ha (b i) v
    rw [he,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hs
    have hz : ⟪b i, v⟫_ℂ = 0 :=
      (mul_eq_mul_right_iff.mp hs).resolve_left (fun h' => h (Complex.ofReal_injective h'))
    rw [OrthonormalBasis.repr_apply_apply,hz,mul_zero,mul_zero]

def atom (i : ι) : E →ₗ[ℂ] E where
  toFun v := (b.repr v i) • b i
  map_add' v w := by simp [add_smul]
  map_smul' a v := by simp [smul_smul]

theorem atom_sum (v : E) : ∑ i, atom b i v = v := b.sum_repr v

include he in
theorem atom_eigen (i : ι) (v : E) : A (atom b i v) = (e i : ℂ) • atom b i v := by
  change A (b.repr v i • b i) = (e i : ℂ) • b.repr v i • b i
  rw [map_smul,he,smul_comm]

#print axioms XuGap.SharpLow.multiplier
#print axioms XuGap.SharpLow.coordinate
#print axioms XuGap.SharpLow.multiplier_square
#print axioms XuGap.SharpLow.multiplier_bound
#print axioms XuGap.SharpLow.eigenspace
#print axioms XuGap.SharpLow.atom
#print axioms XuGap.SharpLow.atom_sum
#print axioms XuGap.SharpLow.atom_eigen

end XuGap.SharpLow
