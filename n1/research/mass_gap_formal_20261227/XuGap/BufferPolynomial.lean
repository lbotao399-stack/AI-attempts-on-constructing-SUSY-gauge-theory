import XuGap.StableSymbol
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Polynomial and continuous real functions of a single Euclidean time step
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}
open scoped Polynomial

def bufferValue (p : FourMomentum) : ℝ := Real.exp (-max p.1 0)

theorem bufferValue_mem (p : FourMomentum) : bufferValue p ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem bufferValue_continuous : Continuous bufferValue := by
  unfold bufferValue
  fun_prop

theorem StableMap.polynomial (a : StableMap D S.buffer) (P : ℝ[X]) :
    StableSymbol S D (fun p => (↑(P.eval (bufferValue p)):ℂ)) := by
  induction P using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.eval_C]
    exact StableSymbol.const _ _ _
  | add P Q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    exact hp.plus hq
  | monomial n c h =>
    have e : StableSymbol S D (fun p => (bufferValue p:ℂ)) := ⟨bufferSymbol_bounded,a⟩
    simp only [pow_succ,← mul_assoc,Polynomial.eval_mul,Polynomial.eval_X,Complex.ofReal_mul] at h ⊢
    exact h.times e

theorem StableMap.real_calculus (a : StableMap D S.buffer) (hd : IsClosed (D : Set H))
    {u : ℝ → ℝ} (h : Continuous u) :
    StableSymbol S D (fun p => (u (bufferValue p):ℂ)) := by
  obtain ⟨C,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  have hg : BoundedSymbol (fun p => (u (bufferValue p):ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp (h.comp bufferValue_continuous)).measurable,
      C,fun p => by rw [Complex.norm_real]; exact hb _ (bufferValue_mem p)⟩
  choose P hP using fun n : ℕ => exists_polynomial_near_of_continuousOn 0 1 u h.continuousOn
    (1/((n:ℝ)+1)) (by positivity)
  have err (n : ℕ) (p : FourMomentum) :
      ‖(↑((P n).eval (bufferValue p)) : ℂ) - ↑(u (bufferValue p))‖ ≤ 1/((n:ℝ)+1) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hP n _ (bufferValue_mem p)).le
  refine StableSymbol.limit hd (fun n => a.polynomial (P n)) hg (C := 1) ?_ ?_
  · intro n p
    exact (err n p).trans (div_le_self zero_le_one (by simp))
  intro p
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => err n p)
    tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms XuGap.bufferValue_mem
#print axioms XuGap.bufferValue_continuous
#print axioms XuGap.StableMap.polynomial
#print axioms XuGap.StableMap.real_calculus

end XuGap
