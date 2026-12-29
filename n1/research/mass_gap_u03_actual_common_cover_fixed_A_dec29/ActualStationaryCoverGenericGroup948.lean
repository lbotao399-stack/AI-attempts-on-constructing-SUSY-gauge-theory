import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NormNum

/-! Countable grouping by the TRUE combined displacement, not by
a finite periodic endpoint. Absolute weight is paid once before
periodization. -/
noncomputable section
namespace XuGap.ActualStationaryCoverGenericGroup948
variable {L A:Type*} [AddCommGroup L] [NormedAddCommGroup A]

def sumPair : L×L ≃ L×L where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by rcases p with ⟨r,s⟩; simp [add_comm]
  right_inv p := by rcases p with ⟨r,s⟩; simp [add_comm]

def grouped (D:L×L → A) (d:L):A:=∑' r:L,D (r,d-r)

theorem grouped_weight (w:L → ℝ) (hw:∀d,1≤w d) (D:L×L → A)
    (hs:Summable (fun p:L×L=>w (p.1+p.2)*‖D p‖)):
    Summable (fun d=>w d*‖grouped D d‖) ∧
      (∑' d,w d*‖grouped D d‖)≤∑' p:L×L,w (p.1+p.2)*‖D p‖:=by
  let f (p:L×L):ℝ:=w (p.1+p.2)*‖D p‖
  let g (p:L×L):ℝ:=w p.1*‖D (p.2,p.1-p.2)‖
  have he:f=g ∘ sumPair:=by
    funext p
    rcases p with ⟨r,s⟩
    simp [f,g,sumPair,add_comm]
  change Summable f at hs
  rw [he] at hs
  have hg:Summable g:=sumPair.summable_iff.mp hs
  have hn:∀p,0≤g p:=fun p=>mul_nonneg ((by norm_num: (0:ℝ)≤1).trans (hw p.1)) (norm_nonneg _)
  have hparts:=(summable_prod_of_nonneg hn).mp hg
  have habs (d:L):Summable (fun r:L=>‖D (r,d-r)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun r=>by simpa [g] using mul_le_mul_of_nonneg_right (hw d) (norm_nonneg (D (r,d-r))))
      (hparts.1 d)
  have hbound (d:L):w d*‖grouped D d‖≤∑' r:L,g (d,r):=by
    unfold grouped
    simp only [g,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (habs d)) ((by norm_num:(0:ℝ)≤1).trans (hw d))
  have hW:Summable (fun d=>w d*‖grouped D d‖):=
    Summable.of_nonneg_of_le (fun d=>mul_nonneg ((by norm_num:(0:ℝ)≤1).trans (hw d)) (norm_nonneg _))
      hbound hparts.2
  refine ⟨hW,?_⟩
  calc
    _≤∑' d:L,∑' r:L,g (d,r):=hW.tsum_le_tsum hbound hparts.2
    _=∑' p:L×L,g p:=hg.tsum_prod.symm
    _=∑' p:L×L,f p:=by rw [he];exact (sumPair.tsum_eq g).symm

end XuGap.ActualStationaryCoverGenericGroup948
end
#print axioms XuGap.ActualStationaryCoverGenericGroup948.grouped_weight
