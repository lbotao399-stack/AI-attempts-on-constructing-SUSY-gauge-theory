import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Exact determinant derivative at identity. The nonidentity
permutation summands have at least two moved coordinates, so every
single differentiated factor leaves a vanishing zero factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Equiv Finset
open scoped BigOperators Matrix
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetDerivativeIdentity432 (E:Matrix I I ℝ):
  HasDerivAt (fun t:ℝ=>(1+t•E).det) (Matrix.trace E) 0:=by
  classical
  let f (p:Equiv.Perm I)(i:I)(t:ℝ):=(1:Matrix I I ℝ) (p i) i+t*E (p i) i
  let v (p:Equiv.Perm I):=∑i:I,(∏j∈(Finset.univ:Finset I).erase i,f p j 0)*E (p i) i
  have hprod (p:Equiv.Perm I):
      HasDerivAt (fun t:ℝ=>∏i:I,f p i t) (v p) 0:=by
    have hf:∀i∈(Finset.univ:Finset I),HasDerivAt (f p i) (E (p i) i) (0:ℝ):=by
      intro i hi
      simpa [f,Function.id_def] using (((hasDerivAt_id (0:ℝ)).mul_const (E (p i) i)).const_add ((1:Matrix I I ℝ) (p i) i))
    simpa only [v,smul_eq_mul] using HasDerivAt.fun_finsetProd hf
  have hv1:v (1:Equiv.Perm I)=Matrix.trace E:=by
    simp [v,f,Matrix.trace,Matrix.one_apply]
  have hv0 (p:Equiv.Perm I)(hp:p≠1):v p=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨a,ha⟩:∃a:I,p a≠a:=by
      by_contra h
      push_neg at h
      exact hp (Equiv.ext h)
    have hb:p (p a)≠p a:=fun h=>ha (p.injective h)
    obtain ⟨j,hji,hj⟩:∃j:I,j≠i ∧ p j≠j:=by
      by_cases hai:a=i
      · exact ⟨p a,by simpa [←hai] using ha,hb⟩
      · exact ⟨a,hai,ha⟩
    have hzero:(∏j∈(Finset.univ:Finset I).erase i,f p j 0)=0:=by
      apply Finset.prod_eq_zero (i:=j)
      · simp [hji]
      · simp [f,Matrix.one_apply,hj]
    rw [hzero,zero_mul]
  have hsum:(∑p:Equiv.Perm I,((Equiv.Perm.sign p:ℤ):ℝ)*v p)=Matrix.trace E:=by
    rw [Finset.sum_eq_single (1:Equiv.Perm I)]
    · simp [hv1]
    · intro p _ hp
      simp [hv0 p hp]
    · simp
  rw [←hsum]
  have heq:(fun t:ℝ=>(1+t•E).det)=(fun t:ℝ=>∑p:Equiv.Perm I,((Equiv.Perm.sign p:ℤ):ℝ)*(∏i:I,f p i t)):=by
    funext t
    simp only [Matrix.det_apply',f,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [heq]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun p _=>(hprod p).const_mul ((Equiv.Perm.sign p:ℤ):ℝ)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetDerivativeIdentity432
