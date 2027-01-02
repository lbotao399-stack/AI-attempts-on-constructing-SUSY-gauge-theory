import SelectedSector.LaplacePhase

/-! Finite sums of the original heat symbols at nonnegative
integer times. The coefficients depend only on physical time and
the approximation order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz

def heatSpan : Submodule ℂ (FourMomentum → ℂ) :=
  Submodule.span ℂ (range fun k : ℕ => originalWordHeatSymbol851 k)

theorem heat_power (k : ℕ) : (fun p : FourMomentum =>
    (Real.exp (-max p.1 0) : ℂ)^k) ∈ heatSpan := by
  apply Submodule.subset_span
  refine ⟨k,funext fun p => ?_⟩
  change originalWordHeatSymbol851 (k:ℝ) p = (Real.exp (-max p.1 0):ℂ)^k
  rw [originalWordHeatSymbol851,← Complex.ofReal_pow,← Real.exp_nat_mul]
  simp only [mul_neg,neg_mul]

theorem heat_polynomial (P : Polynomial ℝ) :
    (fun p : FourMomentum => Complex.ofReal (P.eval (Real.exp (-max p.1 0)))) ∈ heatSpan := by
  induction P using Polynomial.induction_on' with
  | add P Q h₁ h₂ =>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    exact heatSpan.add_mem h₁ h₂
  | monomial k c =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow]
    exact heatSpan.smul_mem (c:ℂ) (heat_power k)

def laplaceSymbol (a : ℕ →₀ ℂ) : FourMomentum → ℂ :=
  Finsupp.linearCombination ℂ (fun k : ℕ => originalWordHeatSymbol851 k) a

structure LaplaceWeights (t : ℝ) where
  a : ℕ → ℕ →₀ ℂ
  bound : ∀ n p, ‖laplaceSymbol (a n) p‖ ≤ 4
  limit : ∀ p, Tendsto (fun n => laplaceSymbol (a n) p) atTop
    (𝓝 (timePhase (max p.1 0) t))

theorem laplace_exists (t : ℝ) : Nonempty (LaplaceWeights t) := by
  obtain ⟨P,hP,lP⟩ := phase_part t Complex.re Complex.continuous_re Complex.abs_re_le_norm
  obtain ⟨Q,hQ,lQ⟩ := phase_part t Complex.im Complex.continuous_im Complex.abs_im_le_norm
  let f (n : ℕ) (p : FourMomentum) :=
    Complex.ofReal ((P n).eval (Real.exp (-max p.1 0))) +
      Complex.I * Complex.ofReal ((Q n).eval (Real.exp (-max p.1 0)))
  have he (n : ℕ) : ∃ a : ℕ →₀ ℂ, laplaceSymbol a = f n := by
    change f n ∈ LinearMap.range (Finsupp.linearCombination ℂ
      (fun k : ℕ => originalWordHeatSymbol851 k))
    rw [Finsupp.range_linearCombination]
    exact heatSpan.add_mem (heat_polynomial (P n))
      (heatSpan.smul_mem Complex.I (heat_polynomial (Q n)))
  choose a ha using he
  refine ⟨⟨a,fun n p => ?_,fun p => ?_⟩⟩
  · have hx : Real.exp (-max p.1 0) ∈ Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
    rw [ha]
    unfold f
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [hP n _ hx,hQ n _ hx]
  simp_rw [ha]
  have h := (lP _ (le_max_right p.1 0)).ofReal.add
    ((lQ _ (le_max_right p.1 0)).ofReal.const_mul Complex.I)
  rwa [mul_comm Complex.I,Complex.re_add_im] at h

def laplace (t : ℝ) := Classical.choice (laplace_exists t)

#print axioms XuGap.SelectedSector.heatSpan
#print axioms XuGap.SelectedSector.heat_power
#print axioms XuGap.SelectedSector.heat_polynomial
#print axioms XuGap.SelectedSector.laplaceSymbol
#print axioms XuGap.SelectedSector.LaplaceWeights
#print axioms XuGap.SelectedSector.laplace_exists
#print axioms XuGap.SelectedSector.laplace
end XuGap.SelectedSector
