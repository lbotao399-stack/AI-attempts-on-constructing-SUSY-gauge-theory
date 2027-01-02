import ActualSharpRadialMayerOnePriceJan02
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! Exact derivative-to-sharp-price receiver for the original
actual protected radial energy F, on the whole actual segment
[0,1] in its smooth local extension. The finite cut quadratic
coefficient remains a separate true physical source receipt.
Use original once-graded Mayer. Taylor remainder uses the
installed vector-valued Mathlib theorem with the conservative
denominator k!, not a claimed sharper integral theorem.
Native coimport pending. -/
namespace Step17Source.Occupied.Marked
open Set
open scoped BigOperators
noncomputable section

theorem actualOldShortTaylorNormBoundJan02(f:ℝ→ℂ)(n:ℕ)(C:ℝ)
    (h:‖iteratedDeriv n f 0‖≤C):
    ‖actualOldShortTaylor432 f n‖≤C/(n.factorial:ℝ):=by
  unfold actualOldShortTaylor432
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Actual Taylor polynomial on the protected closed segment
equals the original radial coefficients defined with ordinary
iterated derivatives, because the actual germ is smooth at
every point, including both endpoints. No differentiation
through a changing discrete selector. -/
theorem actualOldShortTaylorWithinEndpointJan02(f:ℝ→ℂ)(k:ℕ)
    (h0:ContDiffAt ℝ k f 0):
    taylorWithinEval f k (Icc (0:ℝ) 1) 0 1=
      ∑i∈Finset.range (k+1),actualOldShortTaylor432 f i:=by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hki:i≤k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hs:ContDiffAt ℝ i f 0:=h0.of_le (by exact_mod_cast hki)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1))
    hs (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1)]
  simp [actualOldShortTaylor432,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem actualOldShortRemainderDerivativeBoundJan02(f:ℝ→ℂ)(k:ℕ)(C:ℝ)
    (hs:∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ (k+1) f s)
    (hC:∀s∈Icc (0:ℝ) 1,‖iteratedDeriv (k+1) f s‖≤C):
    ‖actualOldShortRemainder432 f k‖≤C/(k.factorial:ℝ):=by
  have hd:ContDiffOn ℝ (k+1) f (Icc (0:ℝ) 1):=
    fun s hmem=>(hs s hmem).contDiffWithinAt
  have hw:∀s∈Icc (0:ℝ) 1,
      ‖iteratedDerivWithin (k+1) f (Icc (0:ℝ) 1) s‖≤C:=by
    intro s hmem
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1))
      (hs s hmem) hmem]
    exact hC s hmem
  have ht:=taylor_mean_remainder_bound (f:=f) (a:=0) (b:=1) (C:=C) (x:=1) (n:=k)
    (by norm_num) hd (by norm_num) hw
  have h0:ContDiffAt ℝ k f 0:=(hs 0 (by norm_num)).of_le (by exact_mod_cast Nat.le_succ k)
  rw [actualOldShortTaylorWithinEndpointJan02 f k h0] at ht
  simpa [actualOldShortRemainder432] using ht

/-- Genuine actual class radial short classical price from
the same finite-cut T2 and exact normalized radial D3,D4,D5
source on its protected chart. No new estimator of the physical
derivatives or of the original selected predictor is introduced. -/
theorem actualSharpClassicalRadialDerivativePriceJan02
    (f:ℝ→ℂ)(β:ℂ)(outer B2 D3 D4 D5:ℝ)
    (ho:0≤outer∧outer≤1)
    (hB2:0≤B2)(hD3:0≤D3)(hD4:0≤D4)(hD5:0≤D5)
    (hsmall:‖β‖*(B2+D3/6+D4/24+D5/24)≤1)
    (h0:outer≠0→actualOldShortTaylor432 f 0=0)
    (h1:outer≠0→actualOldShortTaylor432 f 1=0)
    (h2:outer≠0→‖actualOldShortTaylor432 f 2‖≤B2)
    (h3:outer≠0→‖iteratedDeriv 3 f 0‖≤D3)
    (h4:outer≠0→‖iteratedDeriv 4 f 0‖≤D4)
    (hs:outer≠0→∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ 5 f s)
    (h5:outer≠0→∀s∈Icc (0:ℝ) 1,‖iteratedDeriv 5 f s‖≤D5):
    ‖actualCorrectedRadialClassicalMayerJan02 f β outer 1‖≤
      actualSharpClassicalShortPriceJan02 β B2 (D3/6) (D4/24) (D5/24):=by
  apply actualSharpClassicalRadialMayerOnePriceJan02 f β outer B2
    (D3/6) (D4/24) (D5/24) ho hB2 (by positivity) (by positivity) (by positivity)
    hsmall h0 h1 h2
  · intro hz
    simpa [Nat.factorial] using actualOldShortTaylorNormBoundJan02 f 3 D3 (h3 hz)
  · intro hz
    simpa [Nat.factorial] using actualOldShortTaylorNormBoundJan02 f 4 D4 (h4 hz)
  · intro hz
    simpa [Nat.factorial] using actualOldShortRemainderDerivativeBoundJan02 f 4 D5
      (hs hz) (h5 hz)

/-- Unscaled actual local determinant/Haar/C2 radial degree2
and remainder >=3, in the same physical profile. -/
theorem actualSharpUnscaledRadialDerivativePriceJan02
    (f:ℝ→ℂ)(outer B2 D3:ℝ)
    (ho:0≤outer∧outer≤1)(hB2:0≤B2)(hD3:0≤D3)
    (hsmall:B2+D3/2≤1)
    (h0:outer≠0→actualOldShortTaylor432 f 0=0)
    (h1:outer≠0→actualOldShortTaylor432 f 1=0)
    (h2:outer≠0→‖actualOldShortTaylor432 f 2‖≤B2)
    (hs:outer≠0→∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ 3 f s)
    (h3:outer≠0→∀s∈Icc (0:ℝ) 1,‖iteratedDeriv 3 f s‖≤D3):
    ‖actualCorrectedRadialUnscaledMayerJan02 f outer 1‖≤
      actualSharpUnscaledShortPriceJan02 B2 (D3/2):=by
  apply actualSharpUnscaledRadialMayerOnePriceJan02 f outer B2 (D3/2)
    ho hB2 (by positivity) hsmall h0 h1 h2
  intro hz
  simpa [Nat.factorial] using actualOldShortRemainderDerivativeBoundJan02 f 2 D3 (hs hz) (h3 hz)

end
end Step17Source.Occupied.Marked
