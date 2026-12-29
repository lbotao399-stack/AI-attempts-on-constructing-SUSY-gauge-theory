import XuGap.OriginalShortSeedHitSeries851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L S:Type*}[Fintype L]
/-- Actual finite typed seed-component roster at one site. A
deterministic padded spanning-tree walk of its true m seeds yields
(12.10) exactly; the whole seed energy then pays the reserved
geometric series, independent of the period. -/
theorem originalShortSeedHitFromWalk851
    (m:L→ℕ)(hm:∀ l,0<m l)(w:L→ℝ)(A D:ℕ)
    (roots:Finset S)(neighbors:S→Finset S)
    (hR:roots.card≤A)(hD:∀ s,(neighbors s).card≤D)
    (walk:∀ n,{l:L // m l=n+1}→Fin (2*(n+1)+1)→S)
    (hwi:∀ n,Function.Injective (walk n))
    (hstart:∀ n l,walk n l 0∈roots)
    (hnext:∀ n l (i:Fin (2*(n+1))),walk n l i.succ∈neighbors (walk n l i.castSucc))
    (c:ℝ)(hq:(D:ℝ)^2*Real.exp (-c)≤1/2)
    (hW:∀ l,w l≤Real.exp (-c*(m l:ℝ))):
    ∑ l,w l≤2*(A:ℝ)*((D:ℝ)^2*Real.exp (-c)):=by
  have hCount(n:ℕ):((Finset.univ.filter (fun l=>m l=n+1)).card:ℝ)≤
      (A:ℝ)*((D:ℝ)^2)^(n+1):=by
    have hc:=originalShortSeedWalkCount851 (2*(n+1)) A D roots neighbors hR hD
      (walk n) (hwi n) (hstart n) (hnext n)
    rw [Fintype.card_subtype] at hc
    have hh:((Finset.univ.filter (fun l=>m l=n+1)).card:ℝ)≤(A:ℝ)*(D:ℝ)^(2*(n+1)):=by exact_mod_cast hc
    simpa only [pow_mul] using hh
  let q:=(D:ℝ)^2*Real.exp (-c)
  have hq0:0≤q:=by positivity
  have hp:q≤1/2:=hq
  have hq1:q<1:=by linarith
  have hh:=originalShortSeedHitSeries851 m hm w (A:ℝ) (D:ℝ) q (by positivity) hq0 hq1 hCount c rfl hW
  apply hh.trans
  change (A:ℝ)*q/(1-q)≤2*(A:ℝ)*q
  apply (div_le_iff₀ (by linarith : 0<1-q)).2
  have hAq:0≤(A:ℝ)*q:=mul_nonneg (by positivity) hq0
  have hmul:=mul_nonneg hAq (show 0≤1-2*q by linarith)
  nlinarith only [hmul]
#print axioms originalShortSeedHitFromWalk851
end
end XuGap.NativeSchwartz
