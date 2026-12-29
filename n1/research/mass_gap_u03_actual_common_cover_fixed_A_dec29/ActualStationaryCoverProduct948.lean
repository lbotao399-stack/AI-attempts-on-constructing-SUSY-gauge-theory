import XuGap.ActualStationaryCoverGenericGroup948
import XuGap.ActualStationaryCoverMajorant948
import Mathlib.Tactic.Ring

/-! Exact weighted row product on the actual displacement cover.
All original ordered pairs are retained before periodization. -/
noncomputable section
namespace XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverGenericGroup948 XuGap.ActualStationaryCoverMajorant948
variable {I L A:Type*} [AddCommGroup L] [NormedRing A]

def coverMul (shift:I → L → I) (F G:I → L → A) (x:I) (d:L):A:=
  grouped (fun p:L×L=>F x p.1*G (shift x p.1) p.2) d

def CoverBound (w:L → ℝ) (F:I → L → A) (C:ℝ):Prop:=
  ∀x:I,Summable (fun r=>w r*‖F x r‖) ∧ (∑' r,w r*‖F x r‖)≤C

set_option maxHeartbeats 2000000 in
theorem cover_mul_bound (w:L → ℝ) (hw:∀r,1≤w r)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I → L → I)
    (F G:I → L → A) (C D:ℝ) (hD:0≤D)
    (hF:CoverBound w F C) (hG:CoverBound w G D):
    CoverBound w (coverMul shift F G) (C*D):=by
  intro x
  let f(r:L):ℝ:=w r*‖F x r‖
  let g(y:I)(s:L):ℝ:=w s*‖G y s‖
  let M(p:L×L):ℝ:=f p.1*g (shift x p.1) p.2
  have hf(r:L):0≤f r:=mul_nonneg ((by norm_num:(0:ℝ)≤1).trans (hw r)) (norm_nonneg _)
  have hg(y:I)(s:L):0≤g y s:=mul_nonneg ((by norm_num:(0:ℝ)≤1).trans (hw s)) (norm_nonneg _)
  obtain ⟨hMs,hMbound⟩:=pair_majorant f g (shift x) C D hf hg
    (hF x).1 (fun y=>(hG y).1) (hF x).2 (fun y=>(hG y).2) hD
  have hM:Summable M:=hMs
  have hMb:(∑'p:L×L,M p)≤C*D:=hMbound
  let term(p:L×L):A:=F x p.1*G (shift x p.1) p.2
  have hterm(p:L×L):w (p.1+p.2)*‖term p‖≤M p:=by
    calc
      _≤(w p.1*w p.2)*(‖F x p.1‖*‖G (shift x p.1) p.2‖):=
        mul_le_mul (ht _ _) (norm_mul_le _ _) (norm_nonneg _) (mul_nonneg
          ((by norm_num:(0:ℝ)≤1).trans (hw _)) ((by norm_num:(0:ℝ)≤1).trans (hw _)))
      _=_:=by unfold M f g;ring
  have hTs:Summable (fun p:L×L=>w (p.1+p.2)*‖term p‖):=
    Summable.of_nonneg_of_le (fun p=>mul_nonneg ((by norm_num:(0:ℝ)≤1).trans (hw _)) (norm_nonneg _))
      hterm hM
  obtain ⟨hs,hb⟩:=grouped_weight w hw term hTs
  exact ⟨hs,hb.trans ((hTs.tsum_le_tsum hterm hM).trans hMb)⟩

end XuGap.ActualStationaryCoverProduct948
end
#print axioms XuGap.ActualStationaryCoverProduct948.cover_mul_bound
