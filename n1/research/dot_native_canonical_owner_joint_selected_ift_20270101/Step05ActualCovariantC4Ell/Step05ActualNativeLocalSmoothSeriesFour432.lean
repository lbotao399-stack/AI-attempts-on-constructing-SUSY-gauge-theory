import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! Local smooth-series receiver in finite dimension: original
series has derivative majorants only on a fixed unit chart ball.
One genuine smooth bump localizes it, without replacing the germ.
Used later by the full actual old elliptic row, with polynomial
path occurrence prices and original weighted lift summability. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology ContDiff
open Filter Metric
variable {X I:Type}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]

theorem rawTopNativeLocalSmoothSeriesFour432(f:I→X→ℝ)(v:ℕ→I→ℝ)
    (hf:∀i,ContDiff ℝ 4 (f i))
    (hv:∀k:ℕ,k≤4→Summable (v k))
    (hv0:∀k i,0≤v k i)
    (hB:∀k:ℕ,k≤4→∀i x,x∈closedBall (0:X) 1→‖iteratedFDeriv ℝ k (f i) x‖≤v k i):
    ContDiffAt ℝ 4 (fun x:X=>∑'i,f i x) 0:=by
  let χ:ContDiffBump (0:X):=⟨1/2,1,by norm_num,by norm_num⟩
  have hχ:ContDiff ℝ (⊤:ℕ∞) (χ:X→ℝ):=χ.contDiff
  have hK(k:ℕ):(k:ℕ∞ω)≤(⊤:ℕ∞):=ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hCb(k:ℕ):∃C:ℝ,0≤C∧∀x∈closedBall (0:X) 1,‖iteratedFDeriv ℝ k (χ:X→ℝ) x‖≤C:=by
    obtain ⟨C,hC⟩:∃C:ℝ,∀x∈closedBall (0:X) 1,‖iteratedFDeriv ℝ k (χ:X→ℝ) x‖≤C:=
      (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn
        (hχ.continuous_iteratedFDeriv (hK k)).continuousOn
    exact ⟨max C 0,le_max_right _ _,fun x hx=>(hC x hx).trans (le_max_left _ _)⟩
  choose C hC0 hC using hCb
  let g:=fun (i:I) (x:X)=>χ x*f i x
  let W:=fun (k:ℕ) (i:I)=>∑j∈Finset.range (k+1),(k.choose j:ℝ)*C j*v (k-j) i
  have hg:∀i,ContDiff ℝ 4 (g i):=fun i=>(hχ.of_le (hK 4)).mul (hf i)
  have hW(k:ℕ)(hk:(k:ℕ∞)≤4):Summable (W k):=by
    have hkn:k≤4:=by exact_mod_cast hk
    exact (hasSum_sum (s:=Finset.range (k+1)) (fun j hj=>
      ((hv (k-j) (by omega)).mul_left ((k.choose j:ℝ)*C j)).hasSum)).summable
  have hW0(k:ℕ)(i:I):0≤W k i:=Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (by positivity) (hC0 j)) (hv0 (k-j) i))
  have hbound(k:ℕ)(i:I)(x:X)(hk:(k:ℕ∞)≤4):‖iteratedFDeriv ℝ k (g i) x‖≤W k i:=by
    have hkn:k≤4:=by exact_mod_cast hk
    by_cases hx:x∈closedBall (0:X) 1
    · unfold g W
      refine (norm_iteratedFDeriv_mul_le (hχ.of_le (hK 4)) (hf i) x
        (by exact_mod_cast hkn)).trans ?_
      apply Finset.sum_le_sum
      intro j hj
      have hj':j≤k:=by simpa using hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hC j x hx) (by positivity))
        (hB (k-j) (by omega) i x hx)
        (norm_nonneg _) (mul_nonneg (by positivity) (hC0 j))
    · have hzero:g i=ᶠ[𝓝 x] fun _=>0:=by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hy':1≤dist y (0:X):=le_of_lt (lt_of_not_ge hy)
        unfold g
        rw [χ.zero_of_le_dist hy',zero_mul]
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases hk0:k=0
      · subst k; simpa [norm_iteratedFDeriv_zero] using hW0 0 i
      · rw [iteratedFDeriv_const_of_ne hk0]
        simpa using hW0 k i
  have h:=contDiff_tsum hg hW hbound
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [χ.eventuallyEq_one] with x hx
  unfold g
  rw [hx]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalSmoothSeriesFour432
