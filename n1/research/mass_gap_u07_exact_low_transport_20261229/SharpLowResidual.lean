import XuGap.SharpLowSharp
import XuGap.SharpLowEnergy

/-!
# The sharp norm of the residual and the physical energy error

Both complementary maps have the same upper bound without an
admission rule. On the visible branch the residual only pays the
norm in the open high interval and hence the kinetic energy.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] {c q : ℝ} (hc : 0 < c) (hc' : c < 1)
    {P : E →ₗ[ℂ] E} (hp : Orthogonal P)

include hc in
theorem sum_budget {a b d : ℝ} (h : (1-c^2)*b^2 ≤ c^2*d^2) :
    (1-c^2)*(a+b)^2 ≤ a^2+d^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linarith only [h,sq_nonneg (c^2*a - (1-c^2)*b)]

include hp

theorem residual_budget (F : E →ₗ[ℂ] E) (x : E) :
    (1-c^2)*‖x - recover hc hc' P F x‖^2 ≤ ‖x‖^2 := by
  let v := recover hc hc' P F x
  have he : x - v = hidden P x - (v - P x) := by rw [hidden_apply]; abel
  have h := norm_correction hc hc' F hp x
  have h0 : 0 ≤ 1-c^2 := by nlinarith
  change (1-c^2)*‖x - v‖^2 ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
    h0).trans ((sum_budget hc h).trans_eq ((add_comm _ _).trans (hp.norm_split x)))

variable {b : OrthonormalBasis ι ℂ E} {e : ι → ℝ} (h : Angle b e q c P)
include h

theorem Angle.residual (x : E) :
    (1-c^2)*‖x - recover hc hc' P (project b e q) x‖^2 ≤
      ‖x‖^2 - ‖project b e q x‖^2 := by
  let L := project b e q
  have he : hidden L x - recover hc hc' P L (hidden L x) =
      x - recover hc hc' P L x := by
    rw [hidden_apply,map_sub,h.full hc hc' (project_low b e q x)]
    abel
  have ht := residual_budget hc hc' hp L (hidden L x)
  rw [he] at ht
  exact ht.trans_eq (eq_sub_of_add_eq' ((project_orthogonal b e q).norm_split x))

theorem Angle.energy_error {D : E →ₗ[ℂ] E}
    (hd : ∀ i, adjoint D (D (b i)) = (e i : ℂ) • b i) (hq : 0 ≤ q) (x : E) :
    (1-c^2)*q*‖x - recover hc hc' P (project b e q) x‖^2 ≤ ‖D x‖^2 := by
  rw [mul_comm (1-c^2),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.residual hc hc' hp x) hq).trans (fine_floor b e D hd q x)

#print axioms XuGap.SharpLow.sum_budget
#print axioms XuGap.SharpLow.residual_budget
#print axioms XuGap.SharpLow.Angle.residual
#print axioms XuGap.SharpLow.Angle.energy_error

end XuGap.SharpLow
