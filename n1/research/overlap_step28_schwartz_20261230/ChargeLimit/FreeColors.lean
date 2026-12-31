import ChargeLimit.FreeSpin

/-! Determinantal chiral Wick contractions. Each bilinear has one
colour summed over the adjoint of SU(2). The two chiralities have
opposite internal order, so the two-spin contribution is a determinant. -/
noncomputable section
open Paper Matrix Complex
open scoped Real
namespace ChargeLimit.Free
open Tubes

abbrev Color := Fin 3
abbrev Pair := X × X
abbrev Double := Pair × Pair

def line (a b : Color) (x : X) : Weyl := if a = b then propagator x else 0

def pair (p : Pair) : ℂ := ∑ a : Color, ∑ b : Color, (line a b (p.1-p.2)).det

theorem pair_eq (p : Pair) :
    pair p = 3 / ((π:ℂ)^4 * (‖p.1-p.2‖:ℂ)^6) := by
  unfold pair
  have he (a : Color) : ∑ b : Color, (line a b (p.1-p.2)).det =
      (propagator (p.1-p.2)).det := by
    rw [Finset.sum_eq_single a]
    · simp [line]
    · intro b _ hn
      simp [line,Ne.symm hn]
    · simp
  simp_rw [he,propagator_det]
  simp [Color,div_eq_mul_inv]

def four (p : Double) (M N : Color → Color → Weyl) : ℂ :=
  ∑ a : Color, ∑ b : Color, ∑ c : Color, ∑ d : Color,
  (Matrix.fromBlocks (line a b (p.1.1 - p.1.2)) (M a d)
    (N c b) (line c d (p.2.1 - p.2.2))).det

theorem four_zero (p : Double) : four p 0 0 = pair p.1 * pair p.2 := by
  simp only [four,pair,Pi.zero_apply,Matrix.det_fromBlocks_zero₂₁,
    Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Both outer letters move to the later side. In the translated
integration variables only the two off-diagonal blocks change. -/
def doubled (t : ℝ) (p : Double) : ℂ :=
  four p (fun a d => line a d (p.1.1 - p.2.2 + tick t))
    (fun c b => line c b (p.2.1 - p.1.2 - tick t))

lemma slash_scale (r : ℝ) (x : X) : slash (r • x) = (r:ℂ) • slash x := by
  simp only [slash,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    ← Matrix.smul_mul,smul_neg,Finset.smul_sum,smul_smul]

lemma line_scale (a b : Color) {r : ℝ} (hr : 0 < r) (x : X) :
    (r:ℂ)^3 • line a b (r • x) = line a b x := by
  by_cases he : a = b
  · have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [line,line,if_pos he,if_pos he,propagator,propagator,slash_scale,norm_smul,
      Real.norm_of_nonneg hr.le,Complex.ofReal_mul,smul_smul,smul_smul]
    congr 1
    simp only [mul_pow,_root_.mul_inv_rev]
    field_simp
  · simp [line,he]

end ChargeLimit.Free
