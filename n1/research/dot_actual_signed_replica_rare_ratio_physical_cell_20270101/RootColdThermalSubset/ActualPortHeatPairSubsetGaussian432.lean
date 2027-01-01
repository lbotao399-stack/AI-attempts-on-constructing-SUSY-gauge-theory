import ActualPortMarkedAuxCore432
import ActualPortAuxBlockGaussianProduct432
/-! Exact finite exterior subset expansion of weighted pair projections,
before any Berezin read. No commutativity of the physical Dirac
operator or rank matching is needed. The actual paired spectral
projectors and Words(4) read are a SEPARATE source rebind. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
local instance : Algebra ℚ (actualPortGrass432 n):=Algebra.compHom _ (algebraMap ℚ ℂ)

theorem actualPortHeatPairFormSmul432(t:ℂ)(A:Op n):
    actualPortGrassForm432 (t • A)=t • actualPortGrassForm432 A:=by
  unfold actualPortGrassForm432
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

theorem actualPortHeatPairFormDecomposable432(x y:n→ℂ):
    actualPortGrassForm432 (fun i j=>x i*y j-y i*x j)=
      ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y:=by
  have hx:x=∑i:n,x i • Pi.single i (1:ℂ):=by ext i;simp [Pi.single_apply]
  have hy:y=∑i:n,y i • Pi.single i (1:ℂ):=by ext i;simp [Pi.single_apply]
  have ex:ExteriorAlgebra.ι ℂ x=∑i:n,x i • actualPortGrassGen432 i:=by
    conv_lhs => rw [hx]
    simp [actualPortGrassGen432]
  have ey:ExteriorAlgebra.ι ℂ y=∑i:n,y i • actualPortGrassGen432 i:=by
    conv_lhs => rw [hy]
    simp [actualPortGrassGen432]
  rw [ex,ey,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_smul_comm]
  unfold actualPortGrassForm432
  simp only [sub_smul,Finset.sum_sub_distrib]
  have hswap:(∑ i:n,∑ j:n,(y i*x j) • (actualPortGrassGen432 i*actualPortGrassGen432 j))=
      -(∑ i:n,∑ j:n,(x i*y j) • (actualPortGrassGen432 i*actualPortGrassGen432 j)):=by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have h:=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ)
      ((Pi.single j (1:ℂ)):n→ℂ) ((Pi.single i (1:ℂ)):n→ℂ))
    change actualPortGrassGen432 j*actualPortGrassGen432 i= - (actualPortGrassGen432 i*actualPortGrassGen432 j) at h
    rw [h,smul_neg,mul_comm]
  rw [hswap,sub_neg_eq_add]
  module

theorem actualPortHeatPairFormSquareZero432(x y:n→ℂ):
    actualPortGrassForm432 (fun i j=>x i*y j-y i*x j)^2=0:=by
  rw [actualPortHeatPairFormDecomposable432,pow_two,mul_assoc]
  have h:=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) y x)
  calc
    _=ExteriorAlgebra.ι ℂ x*((ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ x)*ExteriorAlgebra.ι ℂ y):=by noncomm_ring
    _= -((ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ x)*(ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ y)):=by rw [h];noncomm_ring
    _=0:=by rw [ExteriorAlgebra.ι_sq_zero,zero_mul,neg_zero]

theorem actualPortHeatPairGaussianLinear432(A:Op n)
    (h:actualPortGrassForm432 A^2=0):
    actualPortGrassGaussian432 A=1+actualPortGrassForm432 A:=by
  have he:=actualPortAuxFiniteExp432 (actualPortGrassForm432 A)
    (Fintype.card n+1) (actualPortAuxFormPowerZero432 A)
  have h2:=actualPortAuxFiniteExp432 (actualPortGrassForm432 A) 2 h
  unfold actualPortGrassGaussian432
  rw [←he,h2]
  norm_num [Finset.sum_range_succ]

theorem actualPortHeatPairWeightedFactor432(t:ℂ)(A:Op n)
    (ht:1+t≠0)(hA:actualPortGrassForm432 A^2=0):
    1+t • actualPortGrassGaussian432 A=
      (1+t) • actualPortGrassGaussian432 ((t/(1+t)) • A):=by
  have hs:actualPortGrassForm432 ((t/(1+t)) • A)^2=0:=by
    have hh:actualPortGrassForm432 A*actualPortGrassForm432 A=0:=by simpa [pow_two] using hA
    rw [actualPortHeatPairFormSmul432,pow_two,smul_mul_smul_comm,hh,smul_zero]
  rw [actualPortHeatPairGaussianLinear432 A hA,actualPortHeatPairGaussianLinear432 _ hs,
    actualPortHeatPairFormSmul432,smul_add,smul_add,smul_smul]
  have h:(1+t)*(t/(1+t))=t:=by field_simp
  rw [h,add_smul,one_smul]
  abel

theorem actualPortHeatPairWeightedProduct432(l:List (ℂ×Op n))
    (ht:∀e∈l,1+e.1≠0)(hA:∀e∈l,actualPortGrassForm432 e.2^2=0):
    (l.map fun e=>1+e.1 • actualPortGrassGaussian432 e.2).prod=
      ((l.map fun e=>1+e.1).prod) •
        actualPortGrassGaussian432 ((l.map fun e=>(e.1/(1+e.1)) • e.2).sum):=by
  induction l with
  | nil=>
    simp only [List.map_nil,List.prod_nil,List.sum_nil,one_smul]
    rw [actualPortHeatPairGaussianLinear432 (0:Op n) (by simp [actualPortGrassForm432])]
    simp [actualPortGrassForm432]
  | cons e l ih=>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [actualPortHeatPairWeightedFactor432 e.1 e.2 (ht e (by simp)) (hA e (by simp)),
      ih (fun x hx=>ht x (by simp [hx])) (fun x hx=>hA x (by simp [hx])),
      smul_mul_smul_comm,←actualPortGrassGaussianAdd432]

def actualPortHeatPairSubsetWords432:List (ℂ×Op n)→List (ℂ×Op n)
  | []=>[(1,0)]
  | e::l=>actualPortHeatPairSubsetWords432 l++
    (actualPortHeatPairSubsetWords432 l).map fun b=>(e.1*b.1,e.2+b.2)

theorem actualPortHeatPairSubsetProduct432(l:List (ℂ×Op n)):
    ((actualPortHeatPairSubsetWords432 l).map fun e=>e.1 • actualPortGrassGaussian432 e.2).sum=
      (l.map fun e=>1+e.1 • actualPortGrassGaussian432 e.2).prod:=by
  induction l with
  | nil=>
    have h:=actualPortHeatPairGaussianLinear432 (0:Op n) (by simp [actualPortGrassForm432])
    simp [actualPortHeatPairSubsetWords432,h,actualPortGrassForm432]
  | cons e l ih=>
    simp only [actualPortHeatPairSubsetWords432,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.prod_cons,actualPortGrassGaussianAdd432,mul_smul]
    -- Linear expansion of the true same finite subset roster.
    have h:=actualPortListMulMapSum432 (e.1 • actualPortGrassGaussian432 e.2)
      (fun x=>x.1 • actualPortGrassGaussian432 x.2) (actualPortHeatPairSubsetWords432 l)
    simp only [smul_mul_smul_comm] at h
    simp only [smul_smul]
    rw [h,ih,add_mul,one_mul]

end
end Paper
#print axioms Paper.actualPortHeatPairFormDecomposable432
#print axioms Paper.actualPortHeatPairFormSquareZero432
#print axioms Paper.actualPortHeatPairWeightedFactor432
#print axioms Paper.actualPortHeatPairWeightedProduct432
#print axioms Paper.actualPortHeatPairSubsetProduct432
