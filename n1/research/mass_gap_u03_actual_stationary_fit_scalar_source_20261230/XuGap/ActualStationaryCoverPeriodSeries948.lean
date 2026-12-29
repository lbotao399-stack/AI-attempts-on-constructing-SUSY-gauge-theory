import XuGap.ActualStationaryCoverSeries948
import XuGap.ActualStationaryCoverPeriodization948

/-! Periodization commutes with an absolutely summable common
lift series. No order interchange of a merely pointwise or
conditionally summable approximation is used. -/
noncomputable section
namespace XuGap.ActualStationaryCoverPeriodSeries948
open XuGap.ActualStationaryCoverPeriodization948
variable {I L A:Type*} [DecidableEq I] [NormedRing A] [CompleteSpace A]

set_option maxHeartbeats 1500000 in
theorem period_series (shift:I→L→I) (F:ℕ→I→L→A)
    (C:ℕ→ℝ) (hC:Summable C)
    (h:∀j x,Summable (fun r:L=>‖F j x r‖) ∧ (∑'r,‖F j x r‖)≤C j)
    (x y:I):
    period shift (fun z r=>∑'j:ℕ,F j z r) x y=∑'j:ℕ,period shift (F j) x y:=by
  let f(p:ℕ×L):A:=if shift x p.2=y then F p.1 x p.2 else 0
  have hn(j:ℕ):Summable (fun r:L=>‖f (j,r)‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (h j x).1
    intro r
    dsimp [f]
    split <;> simp [norm_nonneg]
  have hb(j:ℕ):(∑'r:L,‖f (j,r)‖)≤C j:=by
    apply ((hn j).tsum_le_tsum _ (h j x).1).trans (h j x).2
    intro r
    dsimp [f]
    split <;> simp [norm_nonneg]
  have hsum:Summable (fun j:ℕ=>∑'r:L,‖f (j,r)‖):=
    Summable.of_nonneg_of_le (fun _=>tsum_nonneg fun _=>norm_nonneg _) hb hC
  have hfn:Summable (fun p:ℕ×L=>‖f p‖):=
    (summable_prod_of_nonneg (fun p=>norm_nonneg (f p))).mpr ⟨hn,hsum⟩
  have hf:Summable f:=Summable.of_norm hfn
  let g(p:L×ℕ):A:=f (p.2,p.1)
  have hg:Summable g:=(Equiv.prodComm L ℕ).summable_iff.mpr hf
  unfold period
  calc
    _=(∑'r:L,∑'j:ℕ,g (r,j)):=by
      apply tsum_congr
      intro r
      by_cases hr:shift x r=y <;> simp [g,f,hr]
    _=∑'p:L×ℕ,g p:=hg.tsum_prod.symm
    _=∑'p:ℕ×L,f p:=(Equiv.prodComm L ℕ).tsum_eq f
    _=∑'j:ℕ,∑'r:L,f (j,r):=hf.tsum_prod
    _=_:=rfl

end XuGap.ActualStationaryCoverPeriodSeries948
end
#print axioms XuGap.ActualStationaryCoverPeriodSeries948.period_series
