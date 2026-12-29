import XuGap.ActualStationaryCoverGenericGroup948
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual curvature-concat price is summed on the integer
cover before periodization. This generic lemma only pays the
given pairwise bound, with the actual first and second moments. -/
noncomputable section
namespace XuGap.ActualStationaryCoverGenericDefect948
open XuGap.ActualStationaryCoverGenericGroup948
variable {L A:Type*} [AddCommGroup L] [NormedAddCommGroup A]

set_option maxHeartbeats 1000000 in
theorem moment_group (w len α:L→ℝ) (hw:∀r,1≤w r)
    (hα:∀r,0≤α r) (hαs:Summable α)
    (hβs:Summable (fun r=>α r*(len r)^2))
    (δ M0 M2:ℝ) (hδ:0≤δ) (_hM0:0≤M0)
    (hm0:∑'r,α r≤M0) (hm2:∑'r,α r*(len r)^2≤M2)
    (D:L×L→A)
    (hD:∀p:L×L,w (p.1+p.2)*‖D p‖≤
      2*δ*α p.1*α p.2*(len p.1+len p.2)^2):
    Summable (fun d=>w d*‖grouped D d‖) ∧
      (∑'d,w d*‖grouped D d‖)≤8*δ*M2*M0:=by
  let β(r:L):ℝ:=α r*(len r)^2
  have hβ(r:L):0≤β r:=mul_nonneg (hα r) (sq_nonneg _)
  have h1:Summable (fun p:L×L=>β p.1*α p.2):=
    summable_mul_of_summable_norm (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hβ _)] using hβs)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hα _)] using hαs)
  have h2:Summable (fun p:L×L=>α p.1*β p.2):=
    summable_mul_of_summable_norm (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hα _)] using hαs)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hβ _)] using hβs)
  have hh(p:L×L):w (p.1+p.2)*‖D p‖≤4*δ*(β p.1*α p.2+α p.1*β p.2):=by
    apply (hD p).trans
    have hsq:(len p.1+len p.2)^2≤2*((len p.1)^2+(len p.2)^2):=by
      nlinarith [sq_nonneg (len p.1-len p.2)]
    have hm:=mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by positivity:0≤2*δ) (hα p.1)) (hα p.2))
    dsimp [β]
    nlinarith only [hm]
  have hs:= (h1.add h2).mul_left (4*δ)
  have hsD:Summable (fun p:L×L=>w (p.1+p.2)*‖D p‖):=
    Summable.of_nonneg_of_le (fun p=>mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)) hh hs
  obtain ⟨hsGroup,hbound⟩:=grouped_weight w hw D hsD
  refine ⟨hsGroup,hbound.trans ?_⟩
  calc
    _≤∑'p:L×L,4*δ*(β p.1*α p.2+α p.1*β p.2):=hsD.tsum_le_tsum hh hs
    _=8*δ*(∑'r,β r)*(∑'r,α r):=by
      rw [(h1.add h2).tsum_mul_left,h1.tsum_add h2,←hβs.tsum_mul_tsum hαs h1,←hαs.tsum_mul_tsum hβs h2]
      ring
    _=(8*δ)*((∑'r,β r)*(∑'r,α r)):=by ring
    _≤(8*δ)*(M2*M0):=mul_le_mul_of_nonneg_left
       (mul_le_mul hm2 hm0 (tsum_nonneg hα) ((tsum_nonneg hβ).trans hm2)) (by positivity)
    _=8*δ*M2*M0:=by ring

end XuGap.ActualStationaryCoverGenericDefect948
end
#print axioms XuGap.ActualStationaryCoverGenericDefect948.moment_group
