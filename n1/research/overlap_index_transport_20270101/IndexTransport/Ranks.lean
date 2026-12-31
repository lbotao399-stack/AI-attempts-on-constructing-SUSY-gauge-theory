import XuGap.ProjectorTrace

/-! Constancy of the trace of an idempotent on a connected parameter space. -/

noncomputable section

open Filter Topology Set Function
open XuGap.OriginalMeasure
namespace IndexTransport

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {I : Type} [Fintype I] [DecidableEq I]

theorem rank_no_rise (f : X → ℕ) (h : Continuous fun x => (f x : ℝ))
    (a b : X) : f b ≤ f a := by
  by_contra! hlt
  have u : (f a:ℝ) + 1 ≤ f b := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  obtain ⟨x,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    h.continuousOn (show (f a:ℝ)+1/2 ∈ Icc (f a:ℝ) (f b:ℝ) from ⟨by linarith,by linarith⟩)
  have g : f a < f x := by exact_mod_cast (show (f a:ℝ) < (f x:ℝ) by linarith)
  have q : (f a:ℝ)+1 ≤ f x := by exact_mod_cast (Nat.succ_le_of_lt g)
  linarith

theorem fixed_trace (P : X → Matrix I I ℂ) (c : Continuous P)
    (h : ∀ x, P x * P x = P x) (a b : X) : (P a).trace = (P b).trace := by
  let f (x : X) := Module.finrank ℂ (LinearMap.range (P x).mulVecLin)
  have p (x : X) : (P x).trace = (f x : ℂ) := trace_projection _ (h x)
  have k : Continuous fun x => (f x:ℝ) := by
    simpa only [p, Complex.natCast_re] using Complex.continuous_re.comp c.matrix_trace
  rw [p, p, le_antisymm (rank_no_rise f k b a) (rank_no_rise f k a b)]

def minus (S : Matrix I I ℂ) := (1/2:ℂ) • (1-S)

theorem minus_sq {S : Matrix I I ℂ} (h : S*S=1) :
    minus S * minus S = minus S := by
  unfold minus
  rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_sub, mul_one, h,
    show (1:Matrix I I ℂ)-S-(S-1)=(1-S)+(1-S) by abel, ← two_smul ℂ]
  rw [smul_smul, smul_smul]
  norm_num

end IndexTransport

#print axioms IndexTransport.rank_no_rise
#print axioms IndexTransport.fixed_trace
#print axioms IndexTransport.minus_sq
