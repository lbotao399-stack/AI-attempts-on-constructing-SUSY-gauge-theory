import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Exact original MovingObserver Angle(3), on underlying real
Hilbert fibres of the physical complex spin-colour space. The
mean is taken after actual unitary path transport; row probability
and literal R^-4 column occupancy are used once. -/
namespace XuGap.ActualMovingVariance851
open scoped BigOperators InnerProductSpace
noncomputable section
variable {V:Type}[NormedAddCommGroup V][InnerProductSpace ℝ V]
variable {A I J O:Type}[Fintype A][Fintype I][Fintype J][Fintype O]

def mean (w:A→ℝ)(v:A→V):V:=∑ a:A,w a • v a

theorem actualRootVarianceIdentity (w:A→ℝ)(v:A→V)(hrow:∑ a:A,w a=1)(u:V):
    (∑ a:A,w a*‖v a-u‖^2)=
      (∑ a:A,w a*‖v a‖^2)-‖mean w v‖^2+‖mean w v-u‖^2:=by
  have hi:(∑ a:A,w a*⟪v a,u⟫_ℝ)=⟪mean w v,u⟫_ℝ:=by
    simp [mean,sum_inner,real_inner_smul_left]
  have hn:(∑ a:A,w a*‖u‖^2)=‖u‖^2:=by rw [←Finset.sum_mul,hrow,one_mul]
  simp_rw [norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have htwo:(∑ a:A,w a*(2*⟪v a,u⟫_ℝ))=2*⟪mean w v,u⟫_ℝ:=by
    calc
      _=∑ a:A,2*(w a*⟪v a,u⟫_ℝ):=by apply Finset.sum_congr rfl; intro a _; ring
      _=_:=by rw [←Finset.mul_sum,hi]
  rw [htwo,hn]
  ring

theorem actualRootVarianceMin (w:A→ℝ)(v:A→V)(hrow:∑ a:A,w a=1)(u:V):
    (∑ a:A,w a*‖v a-mean w v‖^2)≤∑ a:A,w a*‖v a-u‖^2:=by
  rw [actualRootVarianceIdentity w v hrow (mean w v), actualRootVarianceIdentity w v hrow u]
  simp

def physicalMean (w:I→J→O→ℝ)(v:I→J→O→V)(i:I):V:=
  ∑ j:J,∑ o:O,w i j o • v i j o

theorem actualTransportedRootVariance
    (w:I→J→O→ℝ)(v:I→J→O→V)(hrow:∀ i,∑ j:J,∑ o:O,w i j o=1)(i:I):
    (∑ j:J,∑ o:O,w i j o*‖v i j o-physicalMean w v i‖^2)=
    (∑ j:J,∑ o:O,w i j o*‖v i j o‖^2)-‖physicalMean w v i‖^2:=by
  let p:J×O→ℝ:=fun z=>w i z.1 z.2
  let x:J×O→V:=fun z=>v i z.1 z.2
  have hp:∑ z:J×O,p z=1:=by rw [Fintype.sum_prod_type]; exact hrow i
  have he:mean p x=physicalMean w v i:=by simp [mean,physicalMean,p,x,Fintype.sum_prod_type]
  have h:=actualRootVarianceIdentity p x hp (mean p x)
  rw [sub_self,norm_zero,zero_pow,add_zero] at h <;> norm_num
  rw [he] at h
  simp only [Fintype.sum_prod_type,p,x] at h
  exact h

theorem actualWholePathDeficit
    (w:I→J→O→ℝ)(v:I→J→O→V)(x:J→V)(R:ℝ)
    (hrow:∀ i,∑ j:J,∑ o:O,w i j o=1)
    (hcol:∀ j,R^4*(∑ i:I,∑ o:O,w i j o)=1)
    (hnorm:∀ i j o,‖v i j o‖=‖x j‖):
    (∑ j:J,‖x j‖^2)-R^4*(∑ i:I,‖physicalMean w v i‖^2)=
    R^4*(∑ i:I,∑ j:J,∑ o:O,w i j o*‖v i j o-physicalMean w v i‖^2):=by
  simp_rw [actualTransportedRootVariance w v hrow,hnorm,Finset.sum_sub_distrib,mul_sub]
  have hp:R^4*(∑ i:I,∑ j:J,∑ o:O,w i j o*‖x j‖^2)=∑ j:J,‖x j‖^2:=by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [←Finset.sum_mul]
    calc
      _=(R^4*(∑ i:I,∑ o:O,w i j o))*‖x j‖^2:=by ring
      _=_:=by rw [hcol,one_mul]
  rw [hp]
end
end XuGap.ActualMovingVariance851
#print axioms XuGap.ActualMovingVariance851.actualRootVarianceIdentity
#print axioms XuGap.ActualMovingVariance851.actualRootVarianceMin
#print axioms XuGap.ActualMovingVariance851.actualTransportedRootVariance
#print axioms XuGap.ActualMovingVariance851.actualWholePathDeficit
