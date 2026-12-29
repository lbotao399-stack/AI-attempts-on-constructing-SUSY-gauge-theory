import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace XuGap.NativePairContinuumTraceBound947
noncomputable section
open scoped Matrix BigOperators
abbrev M:=Matrix (Fin 4) (Fin 4) ℂ

/-- Literal p(H_f,H_g) of Pair(9), the same complex half-trace
polarization used on actual grid Gram matrices. -/
def continuumPairPolar (B C:M):ℂ:=
  (Matrix.trace B/2)*(Matrix.trace C/2)-Matrix.trace (B*C)/2

theorem trace_half_entry_bound (B:M) (a:ℝ)
    (hB:∀ i j,‖B i j‖≤a):‖Matrix.trace B/2‖≤2*a:=by
  have htr:‖Matrix.trace B‖≤4*a:=by
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _ : Fin 4,a:=Finset.sum_le_sum fun i _=>hB i i
      _=4*a:=by simp
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  convert htr using 1; ring

theorem continuum_pair_entry_bound (B C:M) (a b:ℝ) (ha:0≤a) (_hb:0≤b)
    (hB:∀ i j,‖B i j‖≤a) (hC:∀ i j,‖C i j‖≤b):
    ‖continuumPairPolar B C‖≤12*a*b:=by
  have hBC(i j:Fin 4):‖(B*C) i j‖≤4*a*b:=by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _ : Fin 4,a*b:=Finset.sum_le_sum fun k _=>by
        rw [norm_mul]
        exact mul_le_mul (hB i k) (hC k j) (norm_nonneg _) ha
      _=4*a*b:=by simp [mul_assoc]
  have h₁:=trace_half_entry_bound B a hB
  have h₂:=trace_half_entry_bound C b hC
  have h₃:=trace_half_entry_bound (B*C) (4*a*b) hBC
  unfold continuumPairPolar
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc
    _≤(2*a)*(2*b)+2*(4*a*b):=
      add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)) h₃
    _=12*a*b:=by ring

/-- An entrywise version of the exact finite compression stability.
The original Band(7) Hilbert/compression estimate supplies these
entry errors; no positivity or invertibility is required for the
error term and no continuum low-column frame is fitted. -/
theorem continuum_pair_entry_diff_bound (B C B' C':M)
    (δB δC a' b:ℝ) (hdB:0≤δB) (hdC:0≤δC) (ha':0≤a') (hb:0≤b)
    (hΔB:∀ i j,‖B i j-B' i j‖≤δB)
    (hΔC:∀ i j,‖C i j-C' i j‖≤δC)
    (hB':∀ i j,‖B' i j‖≤a') (hC:∀ i j,‖C i j‖≤b):
    ‖continuumPairPolar B C-continuumPairPolar B' C'‖≤
      12*(δB*b+a'*δC):=by
  have he:continuumPairPolar B C-continuumPairPolar B' C'=
      continuumPairPolar (B-B') C+continuumPairPolar B' (C-C'):=by
    simp only [continuumPairPolar,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  calc
    _≤12*δB*b+12*a'*δC:=add_le_add
      (continuum_pair_entry_bound (B-B') C δB b hdB hb hΔB hC)
      (continuum_pair_entry_bound B' (C-C') a' δC ha' hdC hB' hΔC)
    _=_:=by ring
end
end XuGap.NativePairContinuumTraceBound947
#print axioms XuGap.NativePairContinuumTraceBound947.trace_half_entry_bound
#print axioms XuGap.NativePairContinuumTraceBound947.continuum_pair_entry_bound
#print axioms XuGap.NativePairContinuumTraceBound947.continuum_pair_entry_diff_bound
