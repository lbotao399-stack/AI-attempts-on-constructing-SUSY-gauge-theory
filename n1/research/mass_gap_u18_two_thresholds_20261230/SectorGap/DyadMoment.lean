import SectorGap.DyadLimit
import SectorGap.Alternating

/-!
# A criterion in terms of one sequence of scalar moments

All operators are evaluated on their common invariant domain.
The moment is nonnegative by symmetry, and it controls the vector
norm at half the order. No spectral measure for D is postulated.
-/

noncomputable section
namespace SectorGap.Defect
open Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Module.End ℂ E} {x : E}

def Read (D : Module.End ℂ E) (x : E) : Prop :=
  ∃ w : ℕ → ℝ, (∀ m, 0 ≤ w m) ∧ ¬ Summable w ∧ ∃ K ≥ (0:ℝ),
    ∀ᶠ m : ℕ in atTop,
      (⟪x,(D^(2*size m)) x⟫_ℂ).re * (w m)^(4*size m) ≤ K * (size m : ℝ)^(4*size m)

theorem read_iff (sym : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ) : Read D x ↔ Sparse D x := by
  have eq (m : ℕ) : (⟪x,(D^(2*size m)) x⟫_ℂ).re = ‖(D^(size m)) x‖^2 := by
    rw [← self_re,move_powers sym,← Module.End.mul_apply,← pow_add,two_mul]
  have degree (m : ℕ) : 4*size m = (2*size m)*2 := by omega
  constructor
  · rintro ⟨w,hw,h,K,hk,e⟩
    refine ⟨w,hw,h,K+1,by positivity,?_⟩
    filter_upwards [e] with m b
    rw [eq,degree,pow_mul (w m),pow_mul (size m : ℝ),← mul_pow] at b
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (K+1)]
    exact b.trans (mul_le_mul_of_nonneg_right (show K ≤ (K+1)^2 by nlinarith) (sq_nonneg _))
  · rintro ⟨w,hw,h,K,hk,e⟩
    refine ⟨w,hw,h,K^2,sq_nonneg _,?_⟩
    filter_upwards [e] with m b
    rw [eq,degree,pow_mul (w m),pow_mul (size m : ℝ),← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (hw m) _)) b _

theorem Growth.sparse (g : Growth D x) : Sparse D x := by
  obtain ⟨C,hc,e⟩ := g
  refine ⟨fun _ => C⁻¹,fun _ => (inv_pos.mpr hc).le,?_,1,zero_le_one,?_⟩
  · intro h
    exact (inv_pos.mpr hc).ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
  · have cv : Tendsto size atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
    filter_upwards [cv.eventually e] with m h
    apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg (inv_pos.mpr hc).le _))
    rw [← mul_pow,mul_right_comm,mul_inv_cancel₀ hc.ne',one_mul,one_mul]

#print axioms SectorGap.Defect.read_iff
#print axioms SectorGap.Defect.Growth.sparse
end SectorGap.Defect
