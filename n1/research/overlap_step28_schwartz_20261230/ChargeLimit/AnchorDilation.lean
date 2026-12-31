import ChargeLimit.AnchorSignal

/-! Exact homogeneity of the three readings after subtracting their value at zero. The list may be an indefinite finite-cutoff approximation. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {m : Word → ℂ} {B : TestFamily}

lemma gram_scale (v : Formal) (r : ℝ) :
    gram (entry m) ((r:ℂ) • v) ((r:ℂ) • v) = (r:ℂ)^2 * gram (entry m) v v := by
  rw [Screen.padded _ Finsupp.support_smul Finsupp.support_smul,
    Screen.padded (entry m) (Finset.Subset.refl v.support) (Finset.Subset.refl v.support)]
  simp only [Finset.mul_sum,Finsupp.smul_apply,smul_eq_mul,star_mul',Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma square_scale (v : Formal) (r : ℝ) :
    GNS.square m ((r:ℂ) • v) = r^2 * GNS.square m v := by
  rw [GNS.square,gram_scale,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

lemma actL_scale (i : Fin 2) (n : ℕ) (b : Paper.Field) (f : Test) (x : Fit) (r : ℝ) :
    actL ((r • x) 0) ((r • x) 1) i n b f = (r:ℂ) • actL (x 0) (x 1) i n b f := by
  rw [left_row _ _ i,left_row (x 0) (x 1) i]
  simp only [Pi.smul_apply,Complex.real_smul,mul_smul,smul_add]

lemma actR_scale (i : Fin 2) (n : ℕ) (b : Paper.Field) (f : Test) (x : Fit) (r : ℝ) :
    actR ((r • x) 0) ((r • x) 1) i n b f = (r:ℂ) • actR (x 0) (x 1) i n b f := by
  rw [right_row _ _ i,right_row (x 0) (x 1) i]
  simp only [Pi.smul_apply,Complex.real_smul,star_mul',Complex.star_def,Complex.conj_ofReal,
    mul_smul,smul_add]

lemma flux_scale (p : Port B) (x : Fit) (r : ℝ) :
    p.flux ((r • x) 0) ((r • x) 1) = (r:ℂ) • p.flux (x 0) (x 1) := by
  have he (μ : Fin 4) (f : Test) :
      Ward.current ((r • x) 0) ((r • x) 1) μ p.d.2.2 f =
        (r:ℂ) • Ward.current (x 0) (x 1) μ p.d.2.2 f := by
    rw [direct_row _ _ μ,direct_row (x 0) (x 1) μ]
    simp only [Pi.smul_apply,Complex.real_smul,mul_smul,smul_add]
  simp only [Port.flux,Ward.equation,he,← Finset.smul_sum,LinearMap.smul_apply]

def transformed (p : Port B) (x : Fit) :=
  Ward.equation (x 0) (x 1) (x 2) p.a.1 p.a.2.1 (.single p.a.2.2 true) (ket [])

lemma transformed_scale (p : Port B) (x : Fit) (r : ℝ) :
    transformed p (r • x) = (r:ℂ) • transformed p x := by
  have he (u : Fit) : transformed p u =
      actL (u 0) (u 1) p.a.2.2 p.a.1 (.bilinear true) p.a.2.1 -
        Ward.response (u 2) p.a.2.2 true p.a.2.1 (ket []) := rfl
  rw [he,he,actL_scale]
  simp only [smul_sub,Pi.smul_apply,Complex.real_smul,Ward.response,if_true,mul_smul,
    LinearMap.smul_apply]

end ChargeLimit.Stability
