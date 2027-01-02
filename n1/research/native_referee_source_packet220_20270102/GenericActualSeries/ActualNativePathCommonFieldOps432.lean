import ActualNativePathCommonJetSeriesPointwise432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {I J K Read:Type}

abbrev ActualNativePathField432(A:ActualCountableColorPath I J Read)(X:Type) :=
  ∀i j,A.Path i j→X→ActualColorBlock

def actualNativePathFieldC2_432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X):Prop :=
  ∀i j p c d,ContDiff ℝ 2 (fun x=>f i j p x c d)

def actualNativePathFieldLine432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)(v u:X):
    ActualNativePathLine432 A :=
  fun i j p t=>f i j p (v+t•u)

theorem actualNativePathFieldLineC2_432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)
    (hf:actualNativePathFieldC2_432 A f)(v u:X):
    actualNativePathLineC2_432 A (actualNativePathFieldLine432 A f v u):=by
  intro i j p c d
  apply (hf i j p c d).comp
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

def actualNativePathFieldMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X):ActualNativePathField432 (A.mul B) X :=
  fun i k p x=>f i p.1 p.2.1 x*g p.1 k p.2.2 x

theorem actualNativePathFieldMulC2_432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X)
    (hf:actualNativePathFieldC2_432 A f)(hg:actualNativePathFieldC2_432 B g):
    actualNativePathFieldC2_432 (A.mul B) (actualNativePathFieldMul432 A B f g):=by
  intro i k p c d
  simp only [actualNativePathFieldMul432,Matrix.mul_apply]
  exact ContDiff.sum (fun e _=>(hf i p.1 p.2.1 c e).mul (hg p.1 k p.2.2 e d))

def actualNativePathFieldPow432[DecidableEq I](A:ActualCountableColorPath I I Read)(f:ActualNativePathField432 A X):
    ∀k,ActualNativePathField432 (A.pow k) X
  | 0 => fun i j _ _=>if i=j then 1 else 0
  | k+1 => actualNativePathFieldMul432 A (A.pow k) f (actualNativePathFieldPow432 A f k)

theorem actualNativePathFieldPowC2_432[DecidableEq I](A:ActualCountableColorPath I I Read)(f:ActualNativePathField432 A X)
    (hf:actualNativePathFieldC2_432 A f):∀k,actualNativePathFieldC2_432 (A.pow k) (actualNativePathFieldPow432 A f k):=by
  intro k
  induction k with
  | zero=>intro i j p c d;exact contDiff_const
  | succ k ih=>exact actualNativePathFieldMulC2_432 A (A.pow k) f (actualNativePathFieldPow432 A f k) hf ih

theorem actualNativePathFieldPowLine432[DecidableEq I](A:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(v u:X):∀k,
    actualNativePathFieldLine432 (A.pow k) (actualNativePathFieldPow432 A f k) v u=
      actualNativePathLinePow432 A (actualNativePathFieldLine432 A f v u) k:=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    change actualNativePathLineMul432 A (A.pow k) (actualNativePathFieldLine432 A f v u)
      (actualNativePathFieldLine432 (A.pow k) (actualNativePathFieldPow432 A f k) v u)=
      actualNativePathLineMul432 A (A.pow k) (actualNativePathFieldLine432 A f v u)
      (actualNativePathLinePow432 A (actualNativePathFieldLine432 A f v u) k)
    rw [ih]

def actualNativePathFieldSeries432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathField432 (A k) X):ActualNativePathField432 (ActualCountableColorPath.series c A) X :=
  fun i j p x=>c p.1 • f p.1 i j p.2 x

theorem actualNativePathFieldSeriesC2_432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathField432 (A k) X)(hf:∀k,actualNativePathFieldC2_432 (A k) (f k)):
    actualNativePathFieldC2_432 (ActualCountableColorPath.series c A) (actualNativePathFieldSeries432 A c f):=by
  intro i j p a b
  simp only [actualNativePathFieldSeries432,Matrix.smul_apply,smul_eq_mul]
  exact contDiff_const.mul (hf p.1 i j p.2 a b)

theorem actualNativePathFieldSeriesLine432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathField432 (A k) X)(v u:X):
    actualNativePathFieldLine432 (ActualCountableColorPath.series c A) (actualNativePathFieldSeries432 A c f) v u=
    actualNativePathLineSeries432 A c (fun k=>actualNativePathFieldLine432 (A k) (f k) v u):=rfl

theorem actualNativePathWeightPowOne432[DecidableEq I](A:ActualCountableColorPath I I Read)
    (hW:∀i j p,1≤A.weight i j p):∀k i j p,1≤(A.pow k).weight i j p:=by
  intro k
  induction k with
  | zero=>intro i j p;exact le_rfl
  | succ k ih=>
    intro i j p
    change 1≤A.weight i p.1 p.2.1*(A.pow k).weight p.1 j p.2.2
    exact one_le_mul_of_one_le_of_one_le (hW i p.1 p.2.1) (ih p.1 j p.2.2)

#print axioms actualNativePathFieldLineC2_432
#print axioms actualNativePathFieldPowC2_432
#print axioms actualNativePathFieldPowLine432
#print axioms actualNativePathFieldSeriesC2_432
#print axioms actualNativePathWeightPowOne432
end
end Step17Source.Occupied.Marked
