import ParityRank.Trace
import ParityRank.Three

/-! Turn the two inverse responses into a signed trace bound without a factor counting the centers. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]

structure Cut (F G : Matrix α ι ℂ) (K L E H X : Matrix ι ι ℂ) (u : ℝ) : Prop where
  split : L + E + H = 1
  low : F * L * K * Gᴴ = (F*K) * X * (G*K)ᴴ
  small : ‖X‖ ≤ u

variable {F G : Matrix α ι ℂ} {K T L E H X : Matrix ι ι ℂ} {P : Matrix α α ℂ}
  {u j m b : ℝ}

omit [DecidableEq α] in
theorem cycle (hs : Pᴴ = P) (hid : P * P = P) (A : Matrix α α ℂ) :
    trace (P * A) = trace (P * A * Pᴴ) := by
  rw [hs,trace_mul_cycle,hid]

omit [DecidableEq α] in
theorem Cut.sandwich (C : Cut F G K L E H X u) (hs : Pᴴ = P) (hid : P * P = P)
    (hf : P * (F*K) = P * (F*T)) (hg : P * (G*K) = P * (G*T)) :
    trace (P * (F*L*K*Gᴴ)) = trace (P * (F*T) * X * (P * (G*T))ᴴ) := by
  rw [cycle hs hid, C.low,← hf,← hg,conjTranspose_mul P]
  simp only [Matrix.mul_assoc]

theorem Cut.low_trace (C : Cut F G K L E H X u) (hs : Pᴴ = P)
    (hid : P * P = P) (hp : ‖P‖ ≤ 1)
    (hf : P * (F*K) = P * (F*T)) (hg : P * (G*K) = P * (G*T))
    (hjm : u ≤ j*m) (hb : m^2 * (size (F*T) * size (G*T)) ≤ b) :
    ‖trace (P * (F*L*K*Gᴴ))‖^2 ≤ j^2 * b := by
  rw [C.sandwich hs hid hf hg]
  refine (compressed_bilinear P _ _ _ hp).trans ?_
  have hX := pow_le_pow_left₀ (norm_nonneg _) (C.small.trans hjm) 2
  rw [mul_pow] at hX
  exact (mul_le_mul_of_nonneg_right hX (mul_nonneg (size_nonneg _) (size_nonneg _))).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))

theorem Cut.split_signal (C : Cut F G K L E H X u)
    (hf : P * (F*K) = P * (F*T)) (W : Matrix α α ℂ) (hw : P*W = 0) :
    trace (F*T*Gᴴ) = trace ((1-P)*(F*T*Gᴴ)) +
      trace (P*(F*L*K*Gᴴ)) + trace (P*(F*E*K*Gᴴ-W)) + trace (P*(F*H*K*Gᴴ)) := by
  simp only [← Matrix.trace_add]
  congr 1
  have h : F*K*Gᴴ = F*L*K*Gᴴ + F*E*K*Gᴴ + F*H*K*Gᴴ := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul,
      ← Matrix.mul_add, ← Matrix.mul_add,C.split,Matrix.mul_one]
  rw [Matrix.mul_sub,hw,sub_zero,Matrix.sub_mul,one_mul,
    ← Matrix.mul_assoc P (F*T), ← hf, Matrix.mul_assoc P, h]
  simp only [Matrix.mul_add]
  abel

#print axioms ParityRank.Cut
#print axioms ParityRank.cycle
#print axioms ParityRank.Cut.sandwich
#print axioms ParityRank.Cut.low_trace
#print axioms ParityRank.Cut.split_signal

end ParityRank
end
