import XuGap.ActualStationaryCoverGenericGroup948
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.NormNum

/-! The common lifted operator series is summed before character
periodization. Absolute weighted row budget & exchange of the
two sums follow from common source coefficient bounds. -/
noncomputable section
namespace XuGap.ActualStationaryCoverSeries948
variable {L A:Type*} [NormedAddCommGroup A]

set_option maxHeartbeats 1000000 in
theorem weighted_series (w:L→ℝ) (hw:∀r,1≤w r)
    (F:ℕ→L→A) (C:ℕ→ℝ) (hC:Summable C)
    (h:∀j,Summable (fun r=>w r*‖F j r‖) ∧ (∑'r,w r*‖F j r‖)≤C j):
    (∀r,Summable (fun j:ℕ=>‖F j r‖)) ∧
      Summable (fun r=>w r*‖∑'j:ℕ,F j r‖) ∧
      (∑'r,w r*‖∑'j:ℕ,F j r‖)≤∑'j,C j:=by
  let f(p:ℕ×L):ℝ:=w p.2*‖F p.1 p.2‖
  have hf:0≤f:=fun p=>mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)
  have hsrows:Summable (fun j:ℕ=>∑'r:L,f (j,r)):=by
    apply Summable.of_nonneg_of_le _ (fun j=>(h j).2) hC
    intro j
    exact tsum_nonneg fun r=>hf (j,r)
  have hs:Summable f:=(summable_prod_of_nonneg hf).mpr ⟨fun j=>(h j).1,hsrows⟩
  let g(p:L×ℕ):ℝ:=f (p.2,p.1)
  have hgs:Summable g:=(Equiv.prodComm L ℕ).summable_iff.mpr hs
  have hgn:0≤g:=fun p=>hf (p.2,p.1)
  have hparts:=(summable_prod_of_nonneg hgn).mp hgs
  have hnorm(r:L):Summable (fun j:ℕ=>‖F j r‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun j=>by simpa [g,f] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (F j r)))
      (hparts.1 r)
  have hb(r:L):w r*‖∑'j:ℕ,F j r‖≤∑'j:ℕ,g (r,j):=by
    change _≤∑'j:ℕ,w r*‖F j r‖
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm r)) (zero_le_one.trans (hw r))
  have hsum:Summable (fun r=>w r*‖∑'j:ℕ,F j r‖):=
    Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (hw r)) (norm_nonneg _)) hb hparts.2
  refine ⟨hnorm,hsum,?_⟩
  calc
    _≤∑'r:L,∑'j:ℕ,g (r,j):=hsum.tsum_le_tsum hb hparts.2
    _=∑'p:L×ℕ,g p:=hgs.tsum_prod.symm
    _=∑'p:ℕ×L,f p:=(Equiv.prodComm L ℕ).tsum_eq f
    _=∑'j:ℕ,∑'r:L,f (j,r):=hs.tsum_prod
    _≤∑'j,C j:=hsrows.tsum_le_tsum (fun j=>(h j).2) hC

end XuGap.ActualStationaryCoverSeries948
end
#print axioms XuGap.ActualStationaryCoverSeries948.weighted_series
