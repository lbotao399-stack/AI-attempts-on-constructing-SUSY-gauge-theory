import XuGap.BufferRamp

/-!
# Undoing the damping on any bounded energy interval

The reciprocal and logarithm are truncated before applying continuous calculus.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}

theorem StableMap.complex_calculus (a : StableMap D S.buffer) (hd : IsClosed (D : Set H))
    {u : ℝ → ℂ} (h : Continuous u) :
    StableSymbol S D (fun p => u (bufferValue p)) := by
  have r := a.real_calculus hd (Complex.continuous_re.comp h)
  have i := a.real_calculus hd (Complex.continuous_im.comp h)
  have e := r.plus (i.times (StableSymbol.const S D Complex.I))
  simp only [Function.comp_apply,Complex.re_add_im] at e
  exact e

def bufferEnergy (e x : ℝ) : ℝ := -Real.log (max x (Real.exp (-e)))

theorem bufferEnergy_cont (e : ℝ) : Continuous (bufferEnergy e) :=
  (Continuous.log (continuous_id.max continuous_const)
    (fun x => ((Real.exp_pos _).trans_le (le_max_right x (Real.exp (-e)))).ne')).neg

theorem bufferEnergy_value (e : ℝ) (p : FourMomentum) :
    bufferEnergy e (bufferValue p) = min (max p.1 0) e := by
  unfold bufferEnergy bufferValue
  rcases le_total (max p.1 0) e with h|h
  · rw [min_eq_left h,max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)),Real.log_exp,neg_neg]
  rw [min_eq_right h,max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h)),Real.log_exp,neg_neg]

theorem StableMap.stable_undo (a : StableMap D S.buffer) (hd : IsClosed (D : Set H))
    {e : ℝ} (he : 0 ≤ e) : StableMap D (S.read (undoBuffer e)) := by
  have k := (a.real_calculus hd (bufferEnergy_cont e).rexp).times (a.closed_cut hd he)
  simp only [bufferEnergy_value] at k
  unfold undoBuffer
  rw [max_eq_left he]
  exact k.2

#print axioms XuGap.StableMap.complex_calculus
#print axioms XuGap.bufferEnergy_cont
#print axioms XuGap.bufferEnergy_value
#print axioms XuGap.StableMap.stable_undo

end XuGap
