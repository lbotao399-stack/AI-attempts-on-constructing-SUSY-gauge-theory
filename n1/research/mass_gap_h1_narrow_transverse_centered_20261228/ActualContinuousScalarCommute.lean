import XuGap.SpectralCells
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) {s:Set ℝ} [CompactSpace s] (m:FourMomentum→s) (hm:Measurable m)
def actualContinuousScalarRead (g:C(s,ℝ)):H→L[ℂ] H :=
  S.read (fun p=> (↑(g (m p)):ℂ))
include hm in
theorem actualContinuousScalar_bounded (g:C(s,ℝ)):
    BoundedSymbol (fun p=> (↑(g (m p)):ℂ)) :=by
  refine ⟨Complex.continuous_ofReal.measurable.comp (g.continuous.measurable.comp hm),‖g‖,fun p=>?_⟩
  rw [Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm g (m p)
include hm in
theorem actualContinuousScalarRead_continuous:
    Continuous (actualContinuousScalarRead S m) :=by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  unfold actualContinuousScalarRead
  rw [←S.sub (actualContinuousScalar_bounded m hm a) (actualContinuousScalar_bounded m hm b)]
  apply S.cost ((actualContinuousScalar_bounded m hm a).diff (actualContinuousScalar_bounded m hm b))
  intro p
  rw [←Complex.ofReal_sub,Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm (a-b) (m p)

include hm in
theorem actualContinuousScalar_commute (B:H→L[ℂ] H)
    (hB:Commute B (S.read (fun p=>(↑((m p:ℝ)):ℂ)))) (g:C(s,ℝ)):
    Commute B (actualContinuousScalarRead S m g):=by
  have hcont:=actualContinuousScalarRead_continuous S m hm
  apply ContinuousMap.induction_on_of_compact (p:=fun g=>Commute B (actualContinuousScalarRead S m g)) _ _ _ _ _ _ g
  · intro r
    unfold actualContinuousScalarRead
    change Commute B (S.read (fun _=>(r:ℂ)))
    rw [S.constant]
    exact (Commute.one_right B).smul_right _
  · exact hB
  · exact hB
  · intro a b ha hb
    have he:actualContinuousScalarRead S m (a+b)=actualContinuousScalarRead S m a+actualContinuousScalarRead S m b:=by
      unfold actualContinuousScalarRead
      have hP:BoundedSymbol (fun p=> (↑(a (m p)):ℂ)+(↑(b (m p)):ℂ)):=
        (actualContinuousScalar_bounded m hm a).plus (actualContinuousScalar_bounded m hm b)
      have hh:=S.sub hP (actualContinuousScalar_bounded m hm b)
      simp only [add_sub_cancel_right] at hh
      have hsum:=sub_eq_iff_eq_add.mp hh.symm
      simpa only [ContinuousMap.add_apply,Complex.ofReal_add] using hsum
    rw [he]
    exact ha.add_right hb
  · intro a b ha hb
    have he:actualContinuousScalarRead S m (a*b)=actualContinuousScalarRead S m a*actualContinuousScalarRead S m b:=by
      unfold actualContinuousScalarRead
      simp only [ContinuousMap.mul_apply,Complex.ofReal_mul]
      exact S.mul (actualContinuousScalar_bounded m hm a) (actualContinuousScalar_bounded m hm b)
    rw [he]
    exact ha.mul_right hb
  · intro a ha
    have hc:IsClosed {g:C(s,ℝ)|Commute B (actualContinuousScalarRead S m g)}:=
      isClosed_eq (continuous_const.mul hcont) (hcont.mul continuous_const)
    exact hc.mem_of_frequently_of_tendsto ha tendsto_id

#print axioms XuGap.actualContinuousScalar_bounded
#print axioms XuGap.actualContinuousScalarRead_continuous
#print axioms XuGap.actualContinuousScalar_commute
end XuGap
