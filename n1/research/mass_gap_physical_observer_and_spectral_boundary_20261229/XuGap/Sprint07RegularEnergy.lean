import XuGap.Sprint07BufferedSchur

/-!
Restriction to the original regular spectral space. An excluded direction
has zero excess and zero observation in the auxiliary full-space test.
It cannot be used to cancel the output of a regular vector.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap
open scoped InnerProductSpace

variable {𝕜 E Y ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  (b : OrthonormalBasis ι 𝕜 E) (e : ι → ℝ) (q τ : ℝ) (B : E →ₗ[𝕜] Y)

/-- The closed lower cutoff is q, in squared units. -/
def regular : E →ₗ[𝕜] E :=
  b.repr.symm.toLinearEquiv.toLinearMap.comp (rows b (fun i => if q ≤ e i then 1 else 0))

def activeEnergy (i : ι) : ℝ := if q ≤ e i then e i else τ

theorem regular_coord (x : E) (i : ι) :
    b.repr (regular b e q x) i = if q ≤ e i then b.repr x i else 0 := by
  change b.repr (b.repr.symm (rows b _ x)) i = _
  rw [b.repr.apply_symm_apply]
  by_cases h : q ≤ e i <;> simp [rows, h]

theorem regular_basis (i : ι) :
    regular b e q (b i) = if q ≤ e i then b i else 0 := by
  classical
  apply b.repr.injective
  apply PiLp.ext
  intro j
  rw [regular_coord]
  by_cases hj : j = i
  · subst j
    split <;> simp
  · by_cases h : q ≤ e i <;> simp [h, EuclideanSpace.single_apply, hj]

theorem regular_idem (x : E) : regular b e q (regular b e q x) = regular b e q x := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [regular_coord, regular_coord]
  split <;> rfl

theorem regular_norm (x : E) : ‖regular b e q x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← parseval b, ← parseval b x]
  apply Finset.sum_le_sum
  intro i _
  rw [regular_coord]
  split
  · exact le_rfl
  · simp [sq_nonneg]

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 Y]

theorem actual_row_coord (y : Y) (i : ι) :
    b.repr (adjoint (B.comp (regular b e q)) y) i =
      if q ≤ e i then ⟪B (b i), y⟫_𝕜 else 0 := by
  rw [b.repr_apply_apply, adjoint_inner_right, comp_apply, regular_basis]
  split <;> simp

theorem actual_row (y : Y) :
    adjoint (B.comp (regular b e q)) y = regular b e q (adjoint B y) := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [actual_row_coord, regular_coord, b.repr_apply_apply, adjoint_inner_right]

variable (D : E →ₗ[𝕜] E)

/-- Diagonalization of the kinetic energy, without a normality or
invertibility requirement on D. -/
theorem kinetic_sum (hD : ∀ i, adjoint D (D (b i)) = (e i : 𝕜) • b i) (x : E) :
    ‖D x‖^2 = ∑ i, e i * ‖b.repr x i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← adjoint_inner_right D,
    ← b.sum_inner_mul_inner, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ⟪b i, adjoint D (D x)⟫_𝕜 = (e i : 𝕜) * ⟪b i, x⟫_𝕜 := by
    rw [adjoint_inner_right, ← adjoint_inner_left D, hD, inner_smul_left,
      RCLike.conj_ofReal]
  rw [hi, mul_left_comm, RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm,
    norm_mul, norm_inner_symm x (b i), b.repr_apply_apply, pow_two]

theorem regular_excess (hD : ∀ i, adjoint D (D (b i)) = (e i : 𝕜) • b i) (x : E) :
    excess b (activeEnergy e q τ) τ x =
      ‖D (regular b e q x)‖^2 - τ * ‖regular b e q x‖^2 := by
  rw [kinetic_sum b e D hD, ← parseval b (regular b e q x), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [regular_coord, activeEnergy]
  split <;> simp [sub_mul]

/-- The primal statement is on the regular spectral space intersected
with the kernel of the unchanged observer. -/
def HighOnHidden : Prop :=
  ∀ u, regular b e q u = u → B u = 0 → τ * ‖u‖^2 ≤ ‖D u‖^2

theorem regular_high_iff (hD : ∀ i, adjoint D (D (b i)) = (e i : 𝕜) • b i) :
    HighOnHidden b e q τ B D ↔
      OptimalRows b (activeEnergy e q τ) τ τ (B.comp (regular b e q)) := by
  rw [← buffered_schur_iff _ _ _ _ _ le_rfl, exact_kernel_iff]
  constructor
  · intro h x hx
    rw [regular_excess b e q τ D hD, sub_nonneg]
    exact h _ (regular_idem b e q x) hx
  · intro h u hu hb
    have hh := h u (by rw [comp_apply, hu, hb])
    rwa [regular_excess b e q τ D hD, hu, sub_nonneg] at hh

omit [FiniteDimensional 𝕜 Y] in
theorem regular_buffer (μ : ℝ) (hτ : τ ≤ μ)
    (hD : ∀ i, adjoint D (D (b i)) = (e i : 𝕜) • b i)
    (h : Buffered b (activeEnergy e q τ) τ μ (B.comp (regular b e q))) :
    HighOnHidden b e q τ B D := by
  intro u hu hb
  have hh := buffer_suffices b _ _ _ _ hτ h u (by rw [comp_apply, hu, hb])
  rwa [regular_excess b e q τ D hD, hu, sub_nonneg] at hh

end XuGap.Sprint07

#print axioms XuGap.Sprint07.regular
#print axioms XuGap.Sprint07.activeEnergy
#print axioms XuGap.Sprint07.regular_coord
#print axioms XuGap.Sprint07.regular_basis
#print axioms XuGap.Sprint07.regular_idem
#print axioms XuGap.Sprint07.regular_norm
#print axioms XuGap.Sprint07.actual_row_coord
#print axioms XuGap.Sprint07.actual_row
#print axioms XuGap.Sprint07.kinetic_sum
#print axioms XuGap.Sprint07.regular_excess
#print axioms XuGap.Sprint07.HighOnHidden
#print axioms XuGap.Sprint07.regular_high_iff
#print axioms XuGap.Sprint07.regular_buffer
