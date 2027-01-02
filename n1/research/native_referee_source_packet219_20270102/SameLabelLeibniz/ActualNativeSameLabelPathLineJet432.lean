import ActualOldNativeColorPathAddScalePrice432
import ActualOldNativeColorPathPowSeriesPrice432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J K Read:Type}

/-- Change only values, never labels, lift, reads, or weight. -/
def actualNativePathWithCoeff432 (A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualColorBlock):ActualCountableColorPath I J Read :=
  { A with coeff := f }

theorem actualNativeSameLabelAddEntryPrice432(A:ActualCountableColorPath I J Read)
    (f g:∀i j,A.Path i j→ActualColorBlock)(i:I)(j:J)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (actualNativePathWithCoeff432 A (fun i j p=>f i j p+g i j p)) i j c d≤
      actualOldNativeColorPathEntryPrice432 (actualNativePathWithCoeff432 A f) i j c d+
      actualOldNativeColorPathEntryPrice432 (actualNativePathWithCoeff432 A g) i j c d:=by
  unfold actualOldNativeColorPathEntryPrice432 actualNativePathWithCoeff432
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro p
  simp only [Matrix.add_apply]
  have hw:=A.weight_nonneg i j p
  rw [←ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _)),←mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw)

theorem actualNativeSameLabelAddRowPrice432(A:ActualCountableColorPath I J Read)
    (f g:∀i j,A.Path i j→ActualColorBlock)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (actualNativePathWithCoeff432 A (fun i j p=>f i j p+g i j p)) i≤
      actualOldNativeColorPathRowPrice432 (actualNativePathWithCoeff432 A f) i+
      actualOldNativeColorPathRowPrice432 (actualNativePathWithCoeff432 A g) i:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  exact actualNativeSameLabelAddEntryPrice432 A f g i.1 j.1 i.2 j.2

theorem actualNativeSameLabelAddColPrice432(A:ActualCountableColorPath I J Read)
    (f g:∀i j,A.Path i j→ActualColorBlock)(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (actualNativePathWithCoeff432 A (fun i j p=>f i j p+g i j p)) j≤
      actualOldNativeColorPathColPrice432 (actualNativePathWithCoeff432 A f) j+
      actualOldNativeColorPathColPrice432 (actualNativePathWithCoeff432 A g) j:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  exact actualNativeSameLabelAddEntryPrice432 A f g i.1 j.1 i.2 j.2

/-- Same literal path family, now with a line of coefficient matrices. -/
abbrev ActualNativePathLine432 (A:ActualCountableColorPath I J Read):Type :=
  ∀i j,A.Path i j→ℝ→ActualColorBlock

def actualNativePathLineC2_432(A:ActualCountableColorPath I J Read)(f:ActualNativePathLine432 A):Prop :=
  ∀i j p c d,ContDiff ℝ 2 (fun t=>f i j p t c d)

def actualNativePathLineAt432(A:ActualCountableColorPath I J Read)(f:ActualNativePathLine432 A)(t:ℝ):
    ActualCountableColorPath I J Read :=
  actualNativePathWithCoeff432 A (fun i j p=>f i j p t)

def actualNativePathLineD1_432(A:ActualCountableColorPath I J Read)(f:ActualNativePathLine432 A)(t:ℝ):
    ActualCountableColorPath I J Read :=
  actualNativePathWithCoeff432 A (fun i j p c d=>deriv (fun t=>f i j p t c d) t)

def actualNativePathLineD2_432(A:ActualCountableColorPath I J Read)(f:ActualNativePathLine432 A)(t:ℝ):
    ActualCountableColorPath I J Read :=
  actualNativePathWithCoeff432 A (fun i j p c d=>iteratedDeriv 2 (fun t=>f i j p t c d) t)

def actualNativePathLineMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathLine432 A)(g:ActualNativePathLine432 B):
    ActualNativePathLine432 (A.mul B) :=
  fun i k p t=>f i p.1 p.2.1 t*g p.1 k p.2.2 t

theorem actualNativePathLineMulC2_432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathLine432 A)(g:ActualNativePathLine432 B)
    (hf:actualNativePathLineC2_432 A f)(hg:actualNativePathLineC2_432 B g):
    actualNativePathLineC2_432 (A.mul B) (actualNativePathLineMul432 A B f g):=by
  intro i k p c d
  simp only [actualNativePathLineMul432,Matrix.mul_apply]
  exact ContDiff.sum (fun e _=>(hf i p.1 p.2.1 c e).mul (hg p.1 k p.2.2 e d))

theorem actualNativePathLineMulD1_432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathLine432 A)(g:ActualNativePathLine432 B)
    (hf:actualNativePathLineC2_432 A f)(hg:actualNativePathLineC2_432 B g)(t:ℝ)(i:I)(k:K)(p:(A.mul B).Path i k):
    (actualNativePathLineD1_432 (A.mul B) (actualNativePathLineMul432 A B f g) t).coeff i k p =
      (actualNativePathLineD1_432 A f t).coeff i p.1 p.2.1*g p.1 k p.2.2 t+
      f i p.1 p.2.1 t*(actualNativePathLineD1_432 B g t).coeff p.1 k p.2.2:=by
  ext c d
  simp only [actualNativePathLineD1_432,actualNativePathWithCoeff432,actualNativePathLineMul432,Matrix.mul_apply,Matrix.add_apply]
  have hF(e:Fin 3):ContDiff ℝ 2 (fun s=>f i p.1 p.2.1 s c e*g p.1 k p.2.2 s e d):=
    (hf i p.1 p.2.1 c e).mul (hg p.1 k p.2.2 e d)
  rw [(HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>((hF e).differentiable (by norm_num) t).hasDerivAt)).deriv,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact deriv_mul ((hf i p.1 p.2.1 c e).differentiable (by norm_num) t)
    ((hg p.1 k p.2.2 e d).differentiable (by norm_num) t)

theorem actualNativePathLineMulD2_432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathLine432 A)(g:ActualNativePathLine432 B)
    (hf:actualNativePathLineC2_432 A f)(hg:actualNativePathLineC2_432 B g)(t:ℝ)(i:I)(k:K)(p:(A.mul B).Path i k):
    (actualNativePathLineD2_432 (A.mul B) (actualNativePathLineMul432 A B f g) t).coeff i k p =
      (actualNativePathLineD2_432 A f t).coeff i p.1 p.2.1*g p.1 k p.2.2 t+
      (2:ℂ) • ((actualNativePathLineD1_432 A f t).coeff i p.1 p.2.1*(actualNativePathLineD1_432 B g t).coeff p.1 k p.2.2)+
      f i p.1 p.2.1 t*(actualNativePathLineD2_432 B g t).coeff p.1 k p.2.2:=by
  ext c d
  simp only [actualNativePathLineD1_432,actualNativePathLineD2_432,actualNativePathWithCoeff432,
    actualNativePathLineMul432,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hF(e:Fin 3):ContDiff ℝ 2 (fun s=>f i p.1 p.2.1 s c e*g p.1 k p.2.2 s e d):=
    (hf i p.1 p.2.1 c e).mul (hg p.1 k p.2.2 e d)
  rw [iteratedDeriv_fun_sum (fun e _=>(hF e).contDiffAt),Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [show (fun s=>f i p.1 p.2.1 s c e*g p.1 k p.2.2 s e d)=
    (fun s=>f i p.1 p.2.1 s c e)*(fun s=>g p.1 k p.2.2 s e d) from rfl,
    iteratedDeriv_mul (hf i p.1 p.2.1 c e).contDiffAt (hg p.1 k p.2.2 e d).contDiffAt]
  norm_num [Finset.sum_range_succ,iteratedDeriv_one,Nat.choose]
  ring

#print axioms actualNativeSameLabelAddEntryPrice432
#print axioms actualNativeSameLabelAddRowPrice432
#print axioms actualNativeSameLabelAddColPrice432
#print axioms actualNativePathLineMulC2_432
#print axioms actualNativePathLineMulD1_432
#print axioms actualNativePathLineMulD2_432
end
end Step17Source.Occupied.Marked
