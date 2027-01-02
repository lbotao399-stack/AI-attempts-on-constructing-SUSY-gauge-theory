import XuGap.OriginalSelectedGaussianScoreMoment944
import Mathlib.Tactic

/-! Positive receiver for the actual numbered Bell partitions
of one differentiated normalized physical Used Gaussian.
A positive normalized derivative of its true covariance carries
t, so every nonempty log jet has a t factor. The exact physical
log-jet derivative source and ordered partitions are supplied
by the original smooth fixed-chart differentiation, not chosen
to fit this bound. This receiver uses one original Gaussian
moment and preserves one t on every positive density score.
Native replay pending. -/
namespace XuGap
open Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
noncomputable section
variable {ι Part Block:Type*}[Fintype ι][DecidableEq ι]
  [DecidableEq Part][DecidableEq Block]

/-- Sum of absolute Bell products; actual complex score is
dominated by it via the original exact partition identity. -/
def actualPositiveBellScoreJan02(family:Finset Part)(blocks:Part→Finset Block)
    (ell:Block→(ι→ℝ)→ℂ)(z:ι→ℝ):ℝ:=
  ∑p∈family,∏j∈blocks p,‖ell j z‖

theorem actualPositiveBellScoreCapJan02
    (family:Finset Part)(blocks:Part→Finset Block)
    (ell:Block→(ι→ℝ)→ℂ)(k:ℕ)(t A:ℝ)
    (ht0:0≤t)(ht1:t≤1)(hA:1≤A)
    (hne:∀p∈family,(blocks p).Nonempty)
    (hcard:∀p∈family,(blocks p).card≤k)
    (hjet:∀p∈family,∀j∈blocks p,∀z,
      ‖ell j z‖≤t*A*(1+∑i:ι,(z i)^2))(z:ι→ℝ):
    0≤actualPositiveBellScoreJan02 family blocks ell z∧
    actualPositiveBellScoreJan02 family blocks ell z≤
      (t*((family.card:ℝ)*A^k))*(1+∑i:ι,(z i)^2)^k:=by
  let R:ℝ:=1+∑i:ι,(z i)^2
  have hR:1≤R:=by
    dsimp [R]
    have hs:0≤∑i:ι,(z i)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    linarith
  have hAR:1≤A*R:=by
    have h:=mul_le_mul hA hR (by norm_num:0≤(1:ℝ)) (by linarith:0≤A)
    simpa using h
  have hpowone:∀n:ℕ,t^n≤1:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih ht0).trans (by simpa using ht1)
  have hsmallpow:∀m:ℕ,0<m→t^m≤t:=by
    intro m hm
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [hn,pow_succ]
    exact (mul_le_mul_of_nonneg_right (hpowone n) ht0).trans_eq (one_mul _)
  have hprod:∀p∈family,(∏j∈blocks p,‖ell j z‖)≤t*(A*R)^k:=by
    intro p hp
    have hh:0<(blocks p).card:=Finset.card_pos.mpr (hne p hp)
    calc
      _≤∏j∈blocks p,t*(A*R):=Finset.prod_le_prod
        (fun _ _=>norm_nonneg _) (fun j hj=>by
          simpa [R,mul_assoc] using hjet p hp j hj z)
      _=(t*(A*R))^(blocks p).card:=by simp
      _=t^(blocks p).card*(A*R)^(blocks p).card:=mul_pow _ _ _
      _≤t*(A*R)^k:=mul_le_mul (hsmallpow _ hh)
        (pow_le_pow_right₀ hAR (hcard p hp)) (pow_nonneg (le_trans zero_le_one hAR) _) ht0
  constructor
  · exact Finset.sum_nonneg fun p _=>Finset.prod_nonneg fun j _=>norm_nonneg _
  · unfold actualPositiveBellScoreJan02
    calc
      _≤∑p∈family,t*(A*R)^k:=Finset.sum_le_sum hprod
      _=(t*((family.card:ℝ)*A^k))*R^k:=by
        rw [Finset.sum_const,mul_pow]
        simp only [nsmul_eq_mul]
        ring
      _=_:=rfl

theorem actualPositiveBellScoreLTwoJan02
    (family:Finset Part)(blocks:Part→Finset Block)
    (ell:Block→(ι→ℝ)→ℂ)(k:ℕ)(t A:ℝ)
    (ht0:0≤t)(ht1:t≤1)(hA:1≤A)
    (hne:∀p∈family,(blocks p).Nonempty)
    (hcard:∀p∈family,(blocks p).card≤k)
    (hjet:∀p∈family,∀j∈blocks p,∀z,
      ‖ell j z‖≤t*A*(1+∑i:ι,(z i)^2))
    (C Q:Matrix ι ι ℝ){K:ℝ}(hK:0<K)(hQ:Q.PosDef)(hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef):
    (∫⁻z,ENNReal.ofReal ((actualPositiveBellScoreJan02 family blocks ell z)^2)
      ∂originalGaussianMeasure944 Q)≤
      ENNReal.ofReal ((t*((family.card:ℝ)*A^k))^2*((2*k).factorial:ℝ)*
        (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)):=by
  exact originalSelectedGaussianScoreLTwo944 C Q hK
    (mul_nonneg ht0 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one hA) _))) hQ hC hcap k
    (actualPositiveBellScoreJan02 family blocks ell)
    (actualPositiveBellScoreCapJan02 family blocks ell k t A
      ht0 ht1 hA hne hcard hjet)

end
end XuGap
