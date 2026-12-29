import XuGap.ActualU03FittedScalarHistory948
import XuGap.ActualU03VariableScalarRemainder948

/-! One physical Z and the actual fitted scalar from T.array and T.reset.
The entropy remainder, positive physical initial bound and effective
coupling margin are genuine original source hypotheses, not inferred
from this finite scalar receiver. -/
noncomputable section
namespace XuGap.OriginalActualFittedPhysicalEntropy851
open scoped BigOperators
open XuGap.ActualStationaryTrialHistory948 XuGap.ActualU03FixedTrajectory948
open XuGap.ActualU03FittedScalarHistory948 XuGap.ActualU03VariableScalarRemainder948

variable {N : ℕ} {State : Type*}

def betaAt (b : Trial N) (s : ℕ) : ℝ := (b ⟨min s N, by omega⟩).re

def logQ (T : TrialSource N State) (b : Trial N) (scalar : State → ℝ)
    (V : ℕ → ℝ) (Z : ℝ) (s : ℕ) : ℝ :=
  Real.log Z - scalarAt T b scalar s + (9/2 : ℝ) * V s * Real.log (betaAt b s)

def resetRemainder (T : TrialSource N State) (b : Trial N) (scalar : State → ℝ)
    (V : ℕ → ℝ) (j : Fin N) : ℝ :=
  scalar ((T.reset j (b j.succ) (T.array b (N-1-j.val))).array)
    - scalar (T.array b (N-1-j.val))
    + (9/2 : ℝ) * (V (j.val+1) - V j.val) * Real.log (betaAt b (j.val+1))

theorem exact_physical_entropy (T : TrialSource N State) (b : Trial N)
    (scalar : State → ℝ) (V : ℕ → ℝ) (Z : ℝ) (hZ : 0 < Z) (s : ℕ) :
    Real.exp (logQ T b scalar V Z s) =
      Real.exp (-scalarAt T b scalar s) *
      Real.exp ((9/2 : ℝ) * V s * Real.log (betaAt b s)) * Z := by
  unfold logQ
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hZ]
  ring

theorem exact_reset_step (T : TrialSource N State) (b : Trial N)
    (scalar : State → ℝ) (V : ℕ → ℝ) (Z : ℝ) (j : Fin N) :
    logQ T b scalar V Z (j.val+1) - logQ T b scalar V Z j.val =
      resetRemainder T b scalar V j +
      (9/2 : ℝ) * V j.val *
        (Real.log (betaAt b (j.val+1)) - Real.log (betaAt b j.val)) := by
  unfold logQ resetRemainder
  rw [← scalar_actual_step T b scalar j]
  ring

theorem all_scales (T : TrialSource N State) (b : Trial N)
    (scalar : State → ℝ) (V : ℕ → ℝ) (Z C D C0 q : ℝ)
    (hq : 1 < q) (hC : 0 ≤ C) (hD : 0 ≤ D) (hC0 : 0 ≤ C0)
    (hV : ∀ j, 0 ≤ V j) (hVol : ∀ j, q * V j ≤ V (j+1))
    (hR : ∀ j : Fin N, |resetRemainder T b scalar V j| ≤ C * V j.val)
    (hB : ∀ j : Fin N,
      |Real.log (betaAt b (j.val+1)) - Real.log (betaAt b j.val)| ≤ D)
    (hInit : |logQ T b scalar V Z 0| ≤ C0 * V 0) :
    ∀ s ≤ N, |logQ T b scalar V Z s| ≤
      (C0 + (C+(9/2 : ℝ)*D)/(q-1))*V s := by
  let K : ℝ := C+(9/2 : ℝ)*D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hstep : ∀ j < N, |logQ T b scalar V Z (j+1)-logQ T b scalar V Z j| ≤ K * V j := by
    intro j hj
    let i : Fin N := ⟨j,hj⟩
    change |logQ T b scalar V Z (i.val+1)-logQ T b scalar V Z i.val| ≤ K*V i.val
    rw [exact_reset_step]
    have hr := hR i
    have hb := hB i
    have hm :
        |(9/2 : ℝ)*V i.val*(Real.log (betaAt b (i.val+1))-Real.log (betaAt b i.val))| ≤
          (9/2 : ℝ)*V i.val*D := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (9/2 : ℝ)*V i.val)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    exact (abs_add_le _ _).trans (by dsimp [K]; linarith)
  have hsum : ∀ s ≤ N,
      |logQ T b scalar V Z s-logQ T b scalar V Z 0| ≤
        ∑ j ∈ Finset.range s, K*V j := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      rw [Finset.sum_range_succ,
        show logQ T b scalar V Z (s+1)-logQ T b scalar V Z 0 =
          (logQ T b scalar V Z (s+1)-logQ T b scalar V Z s) +
          (logQ T b scalar V Z s-logQ T b scalar V Z 0) by ring]
      exact (abs_add_le _ _).trans (by
        linarith [hstep s (by omega),ih (by omega)])
  have hV0 : ∀ s, V 0 ≤ V s := by
    intro s
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      exact ih.trans ((show V s ≤ q*V s by nlinarith [hV s]).trans (hVol s))
  intro s hs
  have H : |logQ T b scalar V Z s-logQ T b scalar V Z 0| ≤ K*(V s/(q-1)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range s,K*V j := hsum s hs
      _ = K*(∑ j ∈ Finset.range s,V j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (variable_volume V q hq hV hVol s) hK
  have H0 := hInit.trans (mul_le_mul_of_nonneg_left (hV0 s) hC0)
  calc
    _ = |(logQ T b scalar V Z s-logQ T b scalar V Z 0)+logQ T b scalar V Z 0| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ K*(V s/(q-1))+C0*V s := add_le_add H H0
    _ = _ := by dsimp [K]; ring

end XuGap.OriginalActualFittedPhysicalEntropy851
end

#print axioms XuGap.OriginalActualFittedPhysicalEntropy851.exact_physical_entropy
#print axioms XuGap.OriginalActualFittedPhysicalEntropy851.exact_reset_step
#print axioms XuGap.OriginalActualFittedPhysicalEntropy851.all_scales
