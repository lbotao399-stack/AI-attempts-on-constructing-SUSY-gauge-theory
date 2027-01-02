import ActualNativeCommonFieldJetAddScale432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J K Read X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def actualNativePathFieldAt432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)(x:X):ActualCountableColorPath I J Read:=
  actualNativePathWithCoeff432 A (fun i j p=>f i j p x)

theorem actualNativePathFieldAtMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X)(x:X):
    actualNativePathFieldAt432 (A.mul B) (actualNativePathFieldMul432 A B f g) x=
      (actualNativePathFieldAt432 A f x).mul (actualNativePathFieldAt432 B g x):=rfl

theorem actualNativePathFieldAtPow432[DecidableEq I](A:ActualCountableColorPath I I Read)(f:ActualNativePathField432 A X)(x:X):
    ∀k,actualNativePathFieldAt432 (A.pow k) (actualNativePathFieldPow432 A f k) x=
      (actualNativePathFieldAt432 A f x).pow k:=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    change actualNativePathFieldAt432 (A.mul (A.pow k)) (actualNativePathFieldMul432 A (A.pow k) f (actualNativePathFieldPow432 A f k)) x= _
    rw [actualNativePathFieldAtMul432,ih]
    rfl

theorem actualNativePathFieldAtSeries432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathField432 (A k) X)(x:X):
    actualNativePathFieldAt432 (ActualCountableColorPath.series c A) (actualNativePathFieldSeries432 A c f) x=
      ActualCountableColorPath.series c (fun k=>actualNativePathFieldAt432 (A k) (f k) x):=rfl

theorem actualNativePathFieldAtAdd432(A B:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X)(x:X):
    actualNativePathFieldAt432 (A.add B) (actualNativePathFieldAdd432 A B f g) x=
      (actualNativePathFieldAt432 A f x).add (actualNativePathFieldAt432 B g x):=by
  change actualNativePathWithCoeff432 (A.add B) (fun i j p=>Sum.elim (f i j) (g i j) p x)=
    actualNativePathWithCoeff432 (A.add B) (fun i j p=>Sum.elim (fun q=>f i j q x) (fun q=>g i j q x) p)
  apply congrArg (actualNativePathWithCoeff432 (A.add B))
  funext i j p
  cases p <;> rfl

theorem actualNativePathFieldAtScale432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(c:ℂ)(x:X):
    actualNativePathFieldAt432 (A.scale c) (actualNativePathFieldScale432 A f c) x=
      (actualNativePathFieldAt432 A f x).scale c:=rfl

#print axioms actualNativePathFieldAtPow432
#print axioms actualNativePathFieldAtSeries432
#print axioms actualNativePathFieldAtAdd432
#print axioms actualNativePathFieldAtScale432
end
end Step17Source.Occupied.Marked
