import EnergyPair.WordGram
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Integer-time measurements with explicit polynomials. The partial
sums in powers of (1-s) approach the energy from below at every
finite momentum. The test itself needs only rational coefficients.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

def partialLog (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (((k:ℝ)+1)⁻¹) * (1-Polynomial.X)^(k+1)

def timeFilter (m n : ℕ) : ℝ[X] :=
  (1+partialLog n)^m * Polynomial.X

theorem partial_eval (s : ℝ) (n : ℕ) :
    (partialLog n).eval s = ∑ k ∈ Finset.range n, (1-s)^(k+1) / ((k:ℝ)+1) := by
  simp [partialLog, Polynomial.eval_finset_sum,div_eq_mul_inv,mul_comm]

theorem buffer_series (p : FourMomentum) :
    HasSum (fun k : ℕ => (1-bufferValue p)^(k+1) / ((k:ℝ)+1)) (max p.1 0) := by
  have h : |1-bufferValue p| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (bufferValue_mem p).2)]
    exact sub_lt_self _ (Real.exp_pos _)
  have q := Real.hasSum_pow_div_log_of_abs_lt_one h
  rw [sub_sub_cancel,bufferValue,Real.log_exp,neg_neg] at q
  exact q

theorem partial_clip (p : FourMomentum) (n : ℕ) :
    (partialLog n).eval (bufferValue p) ∈ Icc (0:ℝ) (max p.1 0) := by
  have h : 0 ≤ 1-bufferValue p := sub_nonneg.mpr (bufferValue_mem p).2
  rw [partial_eval]
  exact ⟨Finset.sum_nonneg (fun _ _ => by positivity),
    sum_le_hasSum _ (fun _ _ => by positivity) (buffer_series p)⟩

theorem partial_limit (p : FourMomentum) :
    Tendsto (fun n => (partialLog n).eval (bufferValue p)) atTop (𝓝 (max p.1 0)) := by
  simpa only [partial_eval] using (buffer_series p).tendsto_sum_nat

theorem explicit_symbol (m n : ℕ) (p : FourMomentum) :
    momentSymbol (timeFilter m n) p =
      ↑((1+(partialLog n).eval (bufferValue p))^m * bufferValue p) := by
  simp [momentSymbol,timeFilter]

theorem explicit_domination (m n : ℕ) (p : FourMomentum) :
    ‖momentSymbol (timeFilter m n) p‖ ≤ ‖heatSymbol m p‖ := by
  have e := partial_clip p n
  have x : 0 ≤ (partialLog n).eval (bufferValue p) := e.1
  have h : 0 ≤ max p.1 0 := le_max_right _ _
  have hv := (bufferValue_mem p).1
  rw [explicit_symbol, heatSymbol,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left e.2 1) m) hv

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H)

theorem explicit_time (m : ℕ) (x : H) :
    Tendsto (fun n => J.read (momentSymbol (timeFilter m n)) x)
      atTop (𝓝 (heat J m x)) := by
  obtain ⟨K,hK⟩ := (heat_bounded m).2
  refine J.strong (fun n => momentSymbol (timeFilter m n)) (heatSymbol m)
    (fun n => moment_bounded _) (heat_bounded m) (K := K+K) ?_ ?_ x
  · intro n p
    exact (norm_sub_le _ _).trans
      (add_le_add ((explicit_domination m n p).trans (hK _)) (hK _))
  intro p
  simp only [explicit_symbol]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((((partial_limit p).const_add 1).pow m).mul_const (bufferValue p))

variable [CompleteSpace H] {J} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    (Z : ContinuumSector J Λ ι)

theorem explicit_times (m : ℕ) (a : Word ι →₀ ℂ) :
    Tendsto (fun n => (testMatrix (wordTimes (gram Z) (timeFilter m) n) a a).re)
      atTop (𝓝 (‖heat J m (linearWord Z.euclideanWord a)‖^2)) := by
  refine ((explicit_time J m (linearWord Z.euclideanWord a)).norm.pow 2).congr'
    (Eventually.of_forall fun n => ?_)
  change _ = (testMatrix (wordTimes (gram Z) (timeFilter m) n) a a).re
  rw [show wordTimes (gram Z) (timeFilter m) n = _ from
    funext fun u => funext (times_entry Z (timeFilter m) n u),test_identity,square_time]

#print axioms XuGap.EnergyPair.partialLog
#print axioms XuGap.EnergyPair.timeFilter
#print axioms XuGap.EnergyPair.partial_eval
#print axioms XuGap.EnergyPair.buffer_series
#print axioms XuGap.EnergyPair.partial_clip
#print axioms XuGap.EnergyPair.partial_limit
#print axioms XuGap.EnergyPair.explicit_symbol
#print axioms XuGap.EnergyPair.explicit_domination
#print axioms XuGap.EnergyPair.explicit_time
#print axioms XuGap.EnergyPair.explicit_times

end XuGap.EnergyPair
