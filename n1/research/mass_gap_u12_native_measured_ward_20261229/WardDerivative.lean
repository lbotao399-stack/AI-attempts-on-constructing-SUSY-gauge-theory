import XuGap.WardEuler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiation of an undivided Gaussian along a real curve

Apply the counted insertion identity recursively to higher degrees.
The only division is by a positive difference of degrees. The rank
of the matrix is allowed to change along the curve.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace XuGap.Measured.PairLaw

variable {I K E : Type*} [Fintype I] (P : PairLaw I K E)

theorem derivative {z : ℝ} {c : ℝ → K} {B : K}
    (ha : ∀ᶠ t in 𝓝 z, P.valid (c t))
    (hd : ∀ i, HasDerivAt (fun t => P.entry (c t) i) (P.entry B i) z)
    {k : ℕ} {x : E} (h : P.homogeneous k x) :
    HasDerivAt (fun t => P.read (c t) x) (P.variation (c z) B x) z := by
  induction k using (measure (fun d => P.dimension - d)).wf.induction generalizing x with
  | h k ih =>
    by_cases hk : P.dimension ≤ k
    · rw [P.no_variation h hk]
      exact (hasDerivAt_const z (P.read (c z) x)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => P.top_constant h hk (c t) (c z))
    have hn : (P.dimension:ℂ) - k ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show P.dimension ≠ k by omega)
    have hs : HasDerivAt
        (fun t => ∑ i, P.entry (c t) i * P.read (c t) (P.put i x))
        (∑ i, (P.entry B i * P.read (c z) (P.put i x) +
          P.entry (c z) i * P.variation (c z) B (P.put i x))) z := by
      apply HasDerivAt.sum
      intro i _
      exact (hd i).mul (ih (k+2) (show P.dimension - (k+2) < P.dimension - k by omega)
        (P.raise h i))
    rw [P.derivative_count h ha.self_of_nhds B] at hs
    have ht := hs.div_const ((P.dimension:ℂ) - k)
    rw [mul_div_cancel_left₀ _ hn] at ht
    apply ht.congr_of_eventuallyEq
    filter_upwards [ha] with t ht
    rw [P.restore h ht,mul_div_cancel_left₀ _ hn]

#print axioms XuGap.Measured.PairLaw.derivative

end XuGap.Measured.PairLaw
