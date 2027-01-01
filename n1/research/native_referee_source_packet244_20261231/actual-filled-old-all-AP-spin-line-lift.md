# Exact old all-AP source pin and winding formula

Correction to terminal source §12, already applied: actual original trajectory is all-four-AP. Native n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean lines45–46 spinSeam(x,μ)=if coord(x,μ).val+1=n then −1 else 1 for EVERY μ; ScheduleCommon n1/research/overlap_adjoint_20261205/overlap_schedule_common_dec26.md lines12–13 explicitly four-axis antiperiodic. Native LatticeDag/Seam.lean seamSign(p,n)=1 if p=0 or Even(sum_μ n_μ), else −1. Thus spinor character (-1)^{sum wraps} for all four axes. Native OriginalActualNativeSameLiftSeam851.sameLiftSeam proves path sign invariant under equal *lifted* signed displacement, and seamAppend preserves actual endpoint. For arbitrary integer lifted displacement z, choose canonical coordinate path; in each coordinate, advancing/retreating across the seam contributes exactly once for each signed wrap. For positive step, floor((x_j+1)/n)−floor(x_j/n) is 1 precisely at wrap, 0 otherwise; for negative, analogous floor difference is −1, giving same sign. Telescoping integer wrap differences along canonical path gives (-1)^{sum_j floor((x_j+z_j)/n)} for initial fundamental x. This is exactly the character used in discrete Fourier sampling k_j=(2πm_j+π)/M on actual cell period M with offsets included (Curvature §2). No seam phase per torus endpoint alone. Temporal-only AP part of older Words introduction is not the selected four-AP source. Root and B1 informed. Native winding formula proof not replayed.

## Minimal actual finite signed shift / plane-wave producer

A particularly small native leaf avoids analytic Fourier basis entirely: fix q:Fin 4→ℂ with q_j^n=−1 (hence q_j≠0 for n>0), and literal native plane column v_q(x)=∏_j q_j^{(coord x j).val}. Then
  spinSeam(x,μ) v_q(advance x μ)=q_μ v_q(x)
exactly; for j≠μ the factors unchanged, for j=μ nonwrap spinSeam=+1 and exponent increments, wrap spinSeam=−1 and endpoint exponent0, while q_μ q_μ^{n−1}=q_μ^n=−1. The reverse step follows from advance(retreat x μ)=x and seam square=1, giving q_μ^{-1}. Induct on signed path with original signedSeam, endSigned to read actual lift eigencharacter ∏ q_j^{signedNet(path)j}. For all-AP roots q_j=exp(iπ(2m_j+1)/n), exact q_j^n=−1; the four finite geometric sums of cross phase ratios give orthogonality (ratio n-th root unity, ratio=1 iff labels equal modulo n). This proof uses *actual* spinSeam on every μ and no temporal-only rotation. Native source minimal candidate:
~~~lean
import XuGap.ActualFiniteSU2OverlapU01
import OriginalActualNativeSignedPathSeam948
namespace XuGap.ActualAllAPWave
noncomputable section
open scoped BigOperators
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]
def axisMode (q : ℂ) (x : Fin n) : ℂ := q^x.val
-- independent finite scalar leaf; explicit actual Fin increment.
theorem axisMode_advance (hN : 2≤n) (q : ℂ) (hq : q^n = -1) (x : Fin n) :
    (if x.val+1=n then (-1:ℂ) else 1)*axisMode q (x+1)=q*axisMode q x := by
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx : x.val<n := x.isLt
  have hv : (x+1).val=(x.val+1)%n := by
    rw [Fin.val_add, show (1:Fin n).val=1 by simp [Nat.mod_eq_of_lt (show 1<n by omega)]]
  by_cases h : x.val+1=n
  · simp only [h,if_true,axisMode,hv,Nat.mod_self,pow_zero,mul_one]
    rw [←pow_succ',h,hq]
  · have hh : x.val+1<n := by omega
    simp only [h,if_false,axisMode,hv,Nat.mod_eq_of_lt hh,one_mul,pow_succ']
end
end XuGap.ActualAllAPWave
~~~
This is source candidate, not native replay. Actual Geometry.lower gives 2≤n, avoiding Fin.val one mod ambiguity. The four-axis theorem multiplies this scalar with other unchanged coordinate factors; existing native advance is literal tuple, fin_cases axis and simp prove other-coordinate equality. This pays exact finite signed free shift and hence operator alias sampling on a dense finite Fourier basis, no contour theorem by itself. No score.
