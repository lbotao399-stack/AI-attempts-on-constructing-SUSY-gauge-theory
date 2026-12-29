import XuGap.OriginalShortGaussianFourCoord851
import XuGap.OriginalShortGaussianLinearWick851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
-- Independent sums over the two actual paired index blocks.
 omit [DecidableEq ι] in theorem originalShortTwoPairSum851 (F G:ι→ι→ℝ):
    (∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,F i j*G k l)=(∑ i:ι,∑ j:ι,F i j)*(∑ k:ι,∑ l:ι,G k l):=by
  simp only [←Finset.mul_sum,←Finset.sum_mul]
 omit [DecidableEq ι] in theorem originalShortCrossPairSum851 (F G:ι→ι→ℝ):
    (∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,F i k*G j l)=(∑ i:ι,∑ k:ι,F i k)*(∑ j:ι,∑ l:ι,G j l):=by
  rw [←originalShortTwoPairSum851 F G]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
 omit [DecidableEq ι] in theorem originalShortOuterPairSum851 (F G:ι→ι→ℝ):
    (∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,F i l*G j k)=(∑ i:ι,∑ l:ι,F i l)*(∑ j:ι,∑ k:ι,G j k):=by
  rw [←originalShortTwoPairSum851 F G]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _=∑ j:ι,∑ l:ι,∑ k:ι,F i l*G j k:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _=_:=by rw [Finset.sum_comm]
variable (q:ι→ℝ)(hq:∀ i,0<q i)
/-- Exact covariance bilinear form on two actual linear functionals of
the same diagonalized Gaussian. For unit q and M rows this is M Mᵀ. -/
def originalShortGaussianCov851 (a b:ι→ℝ):ℝ:=∑ i,a i*b i/(q i)
theorem originalShortGaussianCov_sum851 (a b:ι→ℝ):
    (∑ i:ι,∑ j:ι,a i*b j*originalShortGaussianDelta851 q j i)=originalShortGaussianCov851 q a b:=by
  unfold originalShortGaussianCov851 originalShortGaussianDelta851
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite,div_eq_mul_inv]
include hq in
/-- Actual four arbitrary linear forms; finite expansion, the literal
coordinate pair recursion and finite Fubini produce exactly the three
Wick covariance products in the SAME original normalizing integral. -/
theorem originalShortGaussianFourLinear851 (a b c d:ι→ℝ):
    originalShortGaussianLinearRead851 q [] [a,b,c,d]=
      (originalShortGaussianCov851 q a b*originalShortGaussianCov851 q c d+
       originalShortGaussianCov851 q a c*originalShortGaussianCov851 q b d+
       originalShortGaussianCov851 q a d*originalShortGaussianCov851 q b c)*originalShortGaussianDiagRead851 q []:=by
  simp_rw [originalShortGaussianLinearReadStep851 q hq,originalShortGaussianLinearReadBase851 q,
    originalShortGaussianFourCoord851 q hq,Finset.mul_sum]
  let Z:=originalShortGaussianDiagRead851 q []
  let F (a b:ι→ℝ)(i j:ι):ℝ:=a i*b j*originalShortGaussianDelta851 q j i
  have he:
    (∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,a i*(b j*(c k*(d l*((originalShortGaussianDelta851 q l k*originalShortGaussianDelta851 q j i+
      originalShortGaussianDelta851 q l j*originalShortGaussianDelta851 q k i+
      originalShortGaussianDelta851 q l i*originalShortGaussianDelta851 q k j)*Z)))))=
    (∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,(F a b i j*F c d k l+F a c i k*F b d j l+F a d i l*F b c j k)*Z):=by
    apply Finset.sum_congr rfl;intro i hi
    apply Finset.sum_congr rfl;intro j hj
    apply Finset.sum_congr rfl;intro k hk
    apply Finset.sum_congr rfl;intro l hl
    unfold F;ring
  change _=(originalShortGaussianCov851 q a b*originalShortGaussianCov851 q c d+
       originalShortGaussianCov851 q a c*originalShortGaussianCov851 q b d+
       originalShortGaussianCov851 q a d*originalShortGaussianCov851 q b c)*Z
  rw [he]
  simp only [←Finset.sum_mul,Finset.sum_add_distrib]
  rw [originalShortTwoPairSum851 (F a b) (F c d),originalShortCrossPairSum851 (F a c) (F b d)]
  have hx: (∑ x:ι,∑ y:ι,∑ z:ι,(∑ i:ι,F a d x i)*F b c y z)=(∑ x:ι,∑ i:ι,F a d x i)*(∑ y:ι,∑ z:ι,F b c y z):=by simp only [←Finset.mul_sum,←Finset.sum_mul]
  rw [hx]
  simp only [F,originalShortGaussianCov_sum851]
#print axioms originalShortGaussianCov_sum851
#print axioms originalShortGaussianFourLinear851
end
end XuGap.NativeSchwartz
