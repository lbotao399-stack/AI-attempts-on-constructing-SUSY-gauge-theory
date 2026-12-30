import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The whole weighted spread at one output site
-/

noncomputable section
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] (p : ι → ℝ) (v : ι → E)

def mean : E := ∑ i, (p i : ℂ) • v i

def spread : ℝ := (∑ i, p i * ‖v i‖^2) - ‖mean p v‖^2

theorem centered (hp : ∑ i, p i = 1) (z : E) :
    (∑ i, p i * ‖v i - z‖^2) = spread p v + ‖mean p v - z‖^2 := by
  have hm : (⟪mean p v,z⟫_ℂ).re = ∑ i, p i * (⟪v i,z⟫_ℂ).re := by
    rw [mean,sum_inner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.ofReal_re]
  have he (i : ι) : p i * ‖v i - z‖^2 =
      p i * ‖v i‖^2 - 2 * (p i * (⟪v i,z⟫_ℂ).re) + p i * ‖z‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    change p i * (‖v i‖^2 - 2 * (⟪v i,z⟫_ℂ).re + ‖z‖^2) = _
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← hm,
    ← Finset.sum_mul, hp,one_mul,spread,norm_sub_sq (𝕜 := ℂ)]
  change _ = _ + (‖mean p v‖^2 - 2 * (⟪mean p v,z⟫_ℂ).re + ‖z‖^2)
  ring

theorem spread_eq (hp : ∑ i, p i = 1) :
    spread p v = ∑ i, p i * ‖v i - mean p v‖^2 := by
  rw [centered p v hp,sub_self,norm_zero]
  simp

theorem spread_pos (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i) :
    0 ≤ spread p v := by
  rw [spread_eq p v hp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)

theorem spread_le (hp : ∑ i, p i = 1) (z : E) :
    spread p v ≤ ∑ i, p i * ‖v i - z‖^2 := by
  rw [centered p v hp]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem spread_many {κ : Type*} [Fintype κ] (hp : ∑ i, p i = 1) (z : κ → E) :
    (Fintype.card κ : ℝ) * spread p v ≤ ∑ x, ∑ i, p i * ‖v i - z x‖^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => spread_le p v hp (z x)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

#print axioms XuGap.SharpLow.mean
#print axioms XuGap.SharpLow.spread
#print axioms XuGap.SharpLow.centered
#print axioms XuGap.SharpLow.spread_eq
#print axioms XuGap.SharpLow.spread_pos
#print axioms XuGap.SharpLow.spread_le
#print axioms XuGap.SharpLow.spread_many

end XuGap.SharpLow
