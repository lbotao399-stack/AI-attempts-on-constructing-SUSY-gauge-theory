import Step05ActualOriginalScalarTaylorLinear432

/-! Semantic Wilson half-chord Taylor correction. The exact
physical real chord relation q=s−s²/4 implies coefficient
s/2=q/2+q²/8 through degree4 provided s starts at degree2.
No dropping of genuine degree4 chord term. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopTaylorOrderMul432(f g:ℝ→ℝ)(a b:ℕ)
    (hf:AnalyticAt ℝ f 0)(hg:AnalyticAt ℝ g 0)
    (hfa:∀j<a,rawTopNormalizedTaylor432 f j=0)
    (hgb:∀j<b,rawTopNormalizedTaylor432 g j=0)(k:ℕ)(hk:k<a+b):
    rawTopNormalizedTaylor432 (f*g) k=0:=by
  rw [rawTopNormalizedTaylorProduct432 f g k hf.contDiffAt hg.contDiffAt]
  apply Finset.sum_eq_zero
  intro j hj
  have hle:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hja:j<a
  · rw [hfa j hja,zero_mul]
  · have hb:k-j<b:=by omega
    rw [hgb _ hb,mul_zero]

theorem rawTopTaylorWilsonHalf432(s q:ℝ→ℝ)(hs:AnalyticAt ℝ s 0)(hq:AnalyticAt ℝ q 0)
    (hrel:∀t,q t=s t-s t^2/4)
    (h0:rawTopNormalizedTaylor432 s 0=0)(h1:rawTopNormalizedTaylor432 s 1=0)
    (k:ℕ)(hk:k≤4):
    rawTopNormalizedTaylor432 (fun t=>s t/2) k=
      rawTopNormalizedTaylor432 q k/2+rawTopNormalizedTaylor432 (q*q) k/8:=by
  have hs2:∀j<2,rawTopNormalizedTaylor432 s j=0:=by
    intro j hj
    have he:j=0∨j=1:=by omega
    rcases he with rfl|rfl
    · exact h0
    · exact h1
  have h2:=rawTopTaylorOrderMul432 s s 2 2 hs hs hs2 hs2
  have h3:=rawTopTaylorOrderMul432 (s*s) s 4 2 (hs.mul hs) hs h2 hs2
  have h4:=rawTopTaylorOrderMul432 (s*s) (s*s) 4 4 (hs.mul hs) (hs.mul hs) h2 h2
  have he:(fun t=>s t/2)=((fun t=>q t/2)+(fun t=>(q*q) t/8)+
      (fun t=>((s*s)*s) t/16)-(fun t=>((s*s)*(s*s)) t/128)):=by
    funext t
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    rw [hrel t]
    ring
  rw [he]
  have hq1:AnalyticAt ℝ (fun t=>q t/2) 0:=hq.div_const
  have hq2:AnalyticAt ℝ (fun t=>(q*q) t/8) 0:=(hq.mul hq).div_const
  have hs3:AnalyticAt ℝ (fun t=>((s*s)*s) t/16) 0:=((hs.mul hs).mul hs).div_const
  have hs4:AnalyticAt ℝ (fun t=>((s*s)*(s*s)) t/128) 0:=((hs.mul hs).mul (hs.mul hs)).div_const
  rw [rawTopNormalizedTaylorSub432 _ _ k ((hq1.add hq2).add hs3).contDiffAt hs4.contDiffAt,
      rawTopNormalizedTaylorAdd432 _ _ k (hq1.add hq2).contDiffAt hs3.contDiffAt,
      rawTopNormalizedTaylorAdd432 _ _ k hq1.contDiffAt hq2.contDiffAt]
  simp only [div_eq_inv_mul]
  rw [rawTopNormalizedTaylorScalar432 q _ k hq.contDiffAt,
      rawTopNormalizedTaylorScalar432 (q*q) _ k (hq.mul hq).contDiffAt,
      rawTopNormalizedTaylorScalar432 ((s*s)*s) _ k ((hs.mul hs).mul hs).contDiffAt,
      rawTopNormalizedTaylorScalar432 ((s*s)*(s*s)) _ k ((hs.mul hs).mul (hs.mul hs)).contDiffAt]
  rw [h3 k (by omega),h4 k (by omega)]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopTaylorOrderMul432
#print axioms Step17Source.Occupied.Marked.rawTopTaylorWilsonHalf432
