import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-! A genuine quantitative second-order compact-frame residual
determines the first derivative uniquely; no differentiation of
a selector or fallback branch. -/
namespace Step17Source.Occupied.Marked
open Filter Asymptotics Topology
open scoped Topology
noncomputable section

theorem rawTopNativeFlatQuadraticDerivative432(f g:ℝ→ℝ)(v C:ℝ)(h0:f 0=g 0)
    (hg:HasDerivAt g v 0)(h:∀ᶠ t in 𝓝 (0:ℝ),|f t-g t|≤C*t^2):
    HasDerivAt f v 0:=by
  have hO:(fun t=>f t-g t)=O[𝓝 (0:ℝ)] (fun t=>t^2):=by
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [h] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)] using ht
  have hsmall:=hO.trans_isLittleO (isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by decide))
  have hg':(fun t:ℝ=>g t-g 0-t*v)=o[𝓝 (0:ℝ)] (fun t=>t):=by simpa [smul_eq_mul] using hg.isLittleO
  have hq:=hsmall.add hg'
  apply HasDerivAt.of_isLittleO
  have he:(fun t:ℝ=>f t-g t+(g t-g 0-t*v))=(fun t=>f t-f 0-t*v):=by
    funext t
    rw [h0]
    ring
  rw [he] at hq
  simpa [smul_eq_mul] using hq

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatQuadraticDerivative432
