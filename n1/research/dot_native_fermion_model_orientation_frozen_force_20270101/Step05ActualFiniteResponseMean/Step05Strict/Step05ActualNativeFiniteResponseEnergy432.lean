import Mathlib.Tactic
import Step05ActualNativeSampleMeanEnergy432

/-! Fixed finite response roster: average over all ordered pair
and draw labels. Input energy is summed over actual coarse sites;
label cardinality, not period, prices the output. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Y I O D X:Type}[Fintype Y][Fintype I][Fintype O][Fintype D][Fintype X]
  [Nonempty I][Nonempty O][Nonempty D]

theorem rawTopNativeFiniteAverageSq432 {J:Type}[Fintype J][Nonempty J](f:J→ℝ):
    ((∑i,f i)/(Fintype.card J:ℝ))^2≤(∑i,f i^2)/(Fintype.card J:ℝ):=by
  let h:ℝ:=Fintype.card J
  have hh:0<h:=by unfold h;positivity
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset J) (fun _=>1) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
  change ((∑j,f j)/h)^2≤_
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hh)).2
  field_simp
  nlinarith

theorem rawTopNativeResponseAverageEnergy432(f:Y→I→I→O→ℝ)(B:ℝ)
    (h:∀i j o,∑y,(f y i j o)^2≤B):
    ∑y:Y,∑i:I,(-(∑j:I,∑o:O,f y i j o)/((Fintype.card I:ℝ)*(Fintype.card O:ℝ)))^2≤
      (Fintype.card I:ℝ)*B:=by
  let g:=fun y i (j:I×O)=>f y i j.1 j.2
  let H:ℝ:=Fintype.card (I×O)
  have hH:0<H:=by unfold H;positivity
  have ha(y:Y)(i:I): (-(∑j:I,∑o:O,f y i j o)/((Fintype.card I:ℝ)*(Fintype.card O:ℝ)))^2≤
      (∑j:I×O,(g y i j)^2)/H:=by
    have hh:=rawTopNativeFiniteAverageSq432 (g y i)
    rw [Fintype.sum_prod_type] at hh
    simp [g,H,neg_div,neg_sq,Fintype.card_prod] at hh ⊢
    exact hh
  calc
    _≤∑y:Y,∑i:I,(∑j:I×O,(g y i j)^2)/H:=Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun i _=>ha y i))
    _=(∑i:I,∑j:I×O,∑y:Y,(g y i j)^2)/H:=by
      simp_rw [←Finset.sum_div]
      congr 1
      calc
        _=∑i:I,∑y:Y,∑j:I×O,(g y i j)^2:=Finset.sum_comm
        _=_:=by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _≤(∑i:I,∑j:I×O,B)/H:=div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>h i j.1 j.2))) hH.le
    _=_:=by simp [H,Finset.sum_const,nsmul_eq_mul];field_simp [hH.ne'] <;> ring

theorem rawTopNativeFrameResponseOutputEnergy432(parent:X→Y)(idx:X→I)(hInj:Function.Injective (fun x=>(parent x,idx x)))
    (draw:Y→D→I)(R:Y→I→ℝ)(χ:Y→ℝ):
    ∑x:X,(-χ (parent x)-R (parent x) (idx x)+(∑d:D,R (parent x) (draw (parent x) d))/(Fintype.card D:ℝ))^2≤
      3*((Fintype.card I:ℝ)*∑y:Y,(χ y)^2+(1+(Fintype.card I:ℝ))*∑y:Y,∑i:I,(R y i)^2):=by
  classical
  let m:=fun y:Y=>(∑d:D,R y (draw y d))/(Fintype.card D:ℝ)
  let f:=fun x:X=>(parent x,idx x)
  have hsum:∑x:X,(-χ (parent x)-R (parent x) (idx x)+m (parent x))^2≤
      ∑p:Y×I,(-χ p.1-R p.1 p.2+m p.1)^2:=by
    change (∑x:X,(-χ (f x).1-R (f x).1 (f x).2+m (f x).1)^2)≤_
    rw [←Finset.sum_image (f:=fun p:Y×I=>(-χ p.1-R p.1 p.2+m p.1)^2) (g:=f) (s:=Finset.univ) hInj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have hm(y:Y):(m y)^2≤∑i:I,(R y i)^2:=by
    have hh:=rawTopNativeFiniteAverageSq432 (fun d:D=>R y (draw y d))
    refine hh.trans ?_
    have hD:0<(Fintype.card D:ℝ):=by positivity
    apply (div_le_iff₀ hD).2
    calc
      _≤∑d:D,∑i:I,(R y i)^2:=Finset.sum_le_sum (fun d _=>Finset.single_le_sum (f:=fun i:I=>(R y i)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ (draw y d)))
      _=_:=by simp [nsmul_eq_mul,mul_comm]
  refine hsum.trans ?_
  rw [Fintype.sum_prod_type]
  calc
    _≤∑y:Y,∑i:I,3*((χ y)^2+(R y i)^2+(m y)^2):=Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun i _=>by
      nlinarith [sq_nonneg (χ y-R y i),sq_nonneg (χ y+m y),sq_nonneg (R y i+m y)]))
    _≤∑y:Y,∑i:I,3*((χ y)^2+(R y i)^2+∑j:I,(R y j)^2):=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun i _=>by linarith [hm y]))
    _=_:=by
      simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp_rw [←Finset.mul_sum]
      ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeResponseAverageEnergy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameResponseOutputEnergy432
