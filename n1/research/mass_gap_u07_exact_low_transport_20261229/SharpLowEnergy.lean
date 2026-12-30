import XuGap.SharpLowProject
import XuGap.Sprint07RegularEnergy

/-!
# Energy of the invisible vectors, including mixed vectors
-/

noncomputable section
open LinearMap XuGap.Sprint07
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (D : E →ₗ[ℂ] E)
    (hd : ∀ i, adjoint D (D (b i)) = (e i : ℂ) • b i)

include hd in
theorem energy_pos (i : ι) : 0 ≤ e i := by
  have he : ‖D (b i)‖^2 = e i := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← adjoint_inner_right D,
      hd,inner_smul_right]
    change (↑(e i) * ⟪b i,b i⟫_ℂ : ℂ).re = e i
    simp [inner_self_eq_norm_sq_to_K]
  exact (sq_nonneg _).trans_eq he

include hd in
theorem fine_floor (q : ℝ) (x : E) :
    q * (‖x‖^2 - ‖project b e q x‖^2) ≤ ‖D x‖^2 := by
  rw [kinetic_sum b e D hd,← parseval b x,← parseval b (project b e q x),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [project_coord]
  by_cases hi : e i ≤ q
  · rw [if_pos hi,sub_self,mul_zero]
    exact mul_nonneg (energy_pos b e D hd i) (sq_nonneg _)
  · rw [if_neg hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)

variable {b e D} {P : E →ₗ[ℂ] E} {q c : ℝ}

include hd in
theorem Angle.floor (h : Angle b e q c P) (hq : 0 ≤ q) (hp : Orthogonal P)
    {x : E} (hx : P x = 0) : (1 - c^2) * q * ‖x‖^2 ≤ ‖D x‖^2 := by
  refine le_trans ?_ (fine_floor b e D hd q x)
  rw [mul_comm (1 - c^2),mul_assoc,sub_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h.dual hp hx) _) hq

#print axioms XuGap.SharpLow.energy_pos
#print axioms XuGap.SharpLow.fine_floor
#print axioms XuGap.SharpLow.Angle.floor

end XuGap.SharpLow
