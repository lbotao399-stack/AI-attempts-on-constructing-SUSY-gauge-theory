import XuGap.ActualNativeQColor
import XuGap.ActualNativeBandOperatorMoments
namespace XuGap.ActualNativeColorMatrix
noncomputable section
open scoped InnerProductSpace BigOperators Matrix
open XuGap.MagneticSpin947 XuGap.ActualNativeQColor XuGap.ActualNativeBandOperatorMoments
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeBandHaar

abbrev CIndex:=Fin 3 × Fin 4
def colorBasis (a:CIndex):SC:= !₂[if 0=a.1 then basisSpin a.2 else 0,
  if 1=a.1 then basisSpin a.2 else 0,if 2=a.1 then basisSpin a.2 else 0]

theorem colorBasis_apply (a:CIndex) (i:Fin 3):
    colorBasis a i=if i=a.1 then basisSpin a.2 else 0:=by
  fin_cases i <;> rfl

theorem colorBasis_inner (a:CIndex) (v:SC):⟪colorBasis a,v⟫_ℂ=v a.1 a.2:=by
  rw [PiLp.inner_apply,Finset.sum_eq_single a.1]
  · rw [colorBasis_apply,if_pos rfl]
    simp [basisSpin,EuclideanSpace.inner_single_left]
  · intro j hj hne
    rw [colorBasis_apply,if_neg hne,inner_zero_left]
  · simp

theorem colorBasis_norm (a:CIndex):‖colorBasis a‖=1:=by
  have h:‖colorBasis a‖^2=1:=by
    rw [@norm_sq_eq_re_inner ℂ,colorBasis_inner,colorBasis_apply,if_pos rfl]
    simp [basisSpin,EuclideanSpace.single_apply]
  nlinarith [norm_nonneg (colorBasis a)]

theorem colorBasis_expansion (v:SC):
    ∑ a:CIndex,(v a.1 a.2) • colorBasis a=v:=by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j) ((PiLp.proj (𝕜:=ℂ) 2 (fun _:Fin 3=>Spin) i) (∑ a:CIndex,(v a.1 a.2) • colorBasis a))=v i j
  simp only [map_sum,map_smul,PiLp.proj_apply,colorBasis_apply,apply_ite (EuclideanSpace.proj j),map_zero]
  rw [Fintype.sum_prod_type]
  simp [basisSpin,EuclideanSpace.single_apply,Finset.sum_ite_eq,eq_comm]

def colorEntry (A:COp) (a b:CIndex):ℂ:=⟪colorBasis a,A (colorBasis b)⟫_ℂ

theorem colorEntry_norm (A:COp) (a b:CIndex):‖colorEntry A a b‖≤‖A‖:=by
  unfold colorEntry
  exact (norm_inner_le_norm _ _).trans (by
    rw [colorBasis_norm,one_mul]
    simpa [colorBasis_norm] using A.le_opNorm (colorBasis b))

theorem colorEntry_add (A B:COp) (a b:CIndex):
    colorEntry (A+B) a b=colorEntry A a b+colorEntry B a b:=by
  simp [colorEntry,inner_add_right]

theorem colorEntry_sub (A B:COp) (a b:CIndex):
    colorEntry (A-B) a b=colorEntry A a b-colorEntry B a b:=by
  simp [colorEntry,inner_sub_right]

theorem colorEntry_sum {ι:Type*} (s:Finset ι) (A:ι → COp) (a b:CIndex):
    colorEntry (∑ i∈s,A i) a b=∑ i∈s,colorEntry (A i) a b:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [colorEntry]
  | insert x s hx ih=>simp [Finset.sum_insert hx,colorEntry_add,ih]

theorem colorEntry_one (a b:CIndex):colorEntry 1 a b=if a=b then 1 else 0:=by
  rw [colorEntry,ContinuousLinearMap.one_apply,colorBasis_inner,colorBasis_apply]
  rcases a with ⟨i,j⟩
  rcases b with ⟨l,m⟩
  by_cases hi:i=l <;> by_cases hj:j=m <;>
    simp [hi,hj,basisSpin,EuclideanSpace.single_apply]

theorem colorEntry_star (A:COp) (a b:CIndex):
    colorEntry (star A) a b=star (colorEntry A b a):=by
  rw [colorEntry,colorEntry,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (A (colorBasis a)) (colorBasis b)).symm

theorem colorEntry_mul (A B:COp) (a b:CIndex):
    colorEntry (A*B) a b=∑ c:CIndex,colorEntry A a c*colorEntry B c b:=by
  unfold colorEntry
  rw [ContinuousLinearMap.mul_apply]
  nth_rw 1 [←colorBasis_expansion (B (colorBasis b))]
  rw [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [map_smul,inner_smul_right,colorBasis_inner]
  simp only [smul_eq_mul,colorBasis_inner]
  ring_nf

end
end XuGap.ActualNativeColorMatrix
#print axioms XuGap.ActualNativeColorMatrix.colorBasis_apply
#print axioms XuGap.ActualNativeColorMatrix.colorBasis_inner
#print axioms XuGap.ActualNativeColorMatrix.colorBasis_norm
#print axioms XuGap.ActualNativeColorMatrix.colorBasis_expansion
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_norm
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_add
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_sub
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_sum
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_one
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_star
#print axioms XuGap.ActualNativeColorMatrix.colorEntry_mul
