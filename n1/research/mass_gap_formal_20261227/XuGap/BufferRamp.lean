import XuGap.BufferPolynomial

/-!
# Approximate closed energy cuts by continuous functions of the damping factor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}

def bufferRamp (n : ℕ) (e x : ℝ) :=
  max (1 - (n:ℝ) * max (Real.exp (-e)-x) 0) 0

theorem bufferRamp_cont (n : ℕ) (e : ℝ) : Continuous (bufferRamp n e) := by
  unfold bufferRamp
  fun_prop

theorem bufferRamp_norm (n : ℕ) (e x : ℝ) : ‖(bufferRamp n e x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,bufferRamp,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))) zero_le_one

theorem bufferRamp_limit {e : ℝ} (he : 0 ≤ e) (p : FourMomentum) :
    Tendsto (fun n : ℕ => (bufferRamp n e (bufferValue p) : ℂ)) atTop
      (𝓝 (energySymbol e p)) := by
  by_cases h : p.1 ≤ e
  · have a : Real.exp (-e) ≤ bufferValue p :=
      Real.exp_le_exp.mpr (neg_le_neg (max_le h he))
    simp only [energySymbol,if_pos h,bufferRamp,max_eq_right (sub_nonpos.mpr a),mul_zero,
      sub_zero,max_eq_left zero_le_one,Complex.ofReal_one]
    exact tendsto_const_nhds
  have a : bufferValue p < Real.exp (-e) :=
    Real.exp_lt_exp.mpr (neg_lt_neg ((lt_of_not_ge h).trans_le (le_max_left _ _)))
  have b := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr a)
  rw [energySymbol,if_neg h]
  refine (tendsto_const_nhds (x := (0:ℂ))).congr' ?_
  filter_upwards [b.eventually (eventually_ge_atTop 1)] with n hn
  rw [bufferRamp,max_eq_left (sub_nonneg.mpr a.le),max_eq_right (sub_nonpos.mpr hn),
    Complex.ofReal_zero]

theorem StableMap.closed_cut (a : StableMap D S.buffer) (hd : IsClosed (D : Set H))
    {e : ℝ} (he : 0 ≤ e) : StableSymbol S D (energySymbol e) := by
  refine StableSymbol.limit hd (fun n => a.real_calculus hd (bufferRamp_cont n e))
    (energySymbol_bounded e) (C := 1+1) ?_ (bufferRamp_limit he)
  exact fun n p => (norm_sub_le _ _).trans
    (add_le_add (bufferRamp_norm _ _ _) (energySymbol_unit _ _))

#print axioms XuGap.bufferRamp_cont
#print axioms XuGap.bufferRamp_norm
#print axioms XuGap.bufferRamp_limit
#print axioms XuGap.StableMap.closed_cut

end XuGap
