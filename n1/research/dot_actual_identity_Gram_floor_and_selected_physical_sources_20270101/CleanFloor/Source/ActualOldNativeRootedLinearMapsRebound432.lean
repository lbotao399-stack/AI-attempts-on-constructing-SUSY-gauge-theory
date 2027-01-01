import ActualProtectedRecordRootedLinearCore432
import ActualOldNativeLocalAdjointNorm432

/-! Native real-linear source of literal old direct curl and exact
original rootedBond on its actual record. Finite sums of true
signed path reads, normalized 24/J-fold weights. No arbitrary
linear response matrix supplied. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldCurlLinearMap432(x:Site n)(j k:Fin 4):Cochain n→ₗ[ℝ]ℝ where
  toFun a:=curl a x j k
  map_add' a b:=by simp [curl,Pi.add_apply]; ring
  map_smul' t a:=by simp [curl,Pi.smul_apply,smul_eq_mul]; ring

theorem actualOldCurlLinearMapApply432(x:Site n)(j k:Fin 4)(a:Cochain n):
    actualOldCurlLinearMap432 x j k a=curl a x j k:=rfl

def actualOldStepLinearMap432(x:Site n):Step→(Cochain n→ₗ[ℝ]ℝ)
  | .inl j=>LinearMap.proj (x,j)
  | .inr j=>-LinearMap.proj (retreat x j,j)

theorem actualOldStepLinearMapApply432(x:Site n)(s:Step)(a:Cochain n):
    actualOldStepLinearMap432 x s a=stepVal a x s:=by cases s <;> rfl

def actualOldSignedPathLinearMap432(x:Site n):List Step→(Cochain n→ₗ[ℝ]ℝ)
  | []=>0
  | s::p=>actualOldStepLinearMap432 x s+actualOldSignedPathLinearMap432 (stepEnd x s) p

theorem actualOldSignedPathLinearMapApply432(x:Site n)(p:List Step)(a:Cochain n):
    actualOldSignedPathLinearMap432 x p a=sumSigned a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualOldSignedPathLinearMap432,LinearMap.add_apply,sumSigned,actualOldStepLinearMapApply432,ih]

def actualOldFrameResponseLinearMap432 {S J:Type}[Fintype S][Fintype J]
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(x:S):Cochain n→ₗ[ℝ]ℝ:=
  (-((Fintype.card S:ℝ)⁻¹)) •
    ∑y:S,∑o:J,w o • actualOldSignedPathLinearMap432 (site x) (path x y o)

theorem actualOldFrameResponseLinearMapApply432 {S J:Type}[Fintype S][Fintype J]
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(x:S)(a:Cochain n):
    actualOldFrameResponseLinearMap432 site path w x a=frameResponse site path w a x:=by
  simp [actualOldFrameResponseLinearMap432,LinearMap.sum_apply,actualOldSignedPathLinearMapApply432,frameResponse,div_eq_mul_inv]
  ring

def actualOldRootedBondLinearMap432 {S T J K P:Type}[Fintype S][Fintype T][Fintype J][Fintype K][Fintype P]
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(root:S)(root':T)(left:P→S)(right:P→T)(conn:P→List Step)(weight:P→ℝ):
    Cochain n→ₗ[ℝ]ℝ:=
  ∑i:P,weight i •
    (actualOldFrameResponseLinearMap432 site path w (left i)-actualOldFrameResponseLinearMap432 site path w root+
      actualOldSignedPathLinearMap432 (site (left i)) (conn i)-
      (actualOldFrameResponseLinearMap432 site' path' w' (right i)-actualOldFrameResponseLinearMap432 site' path' w' root'))

theorem actualOldRootedBondLinearMapApply432 {S T J K P:Type}[Fintype S][Fintype T][Fintype J][Fintype K][Fintype P]
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(root:S)(root':T)(left:P→S)(right:P→T)(conn:P→List Step)(weight:P→ℝ)(a:Cochain n):
    actualOldRootedBondLinearMap432 site site' path path' w w' root root' left right conn weight a=
      rootedBond site site' path path' w w' root root' left right conn weight a:=by
  simp [actualOldRootedBondLinearMap432,LinearMap.sum_apply,actualOldFrameResponseLinearMapApply432,
    actualOldSignedPathLinearMapApply432,rootedBond]

end
section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

noncomputable def actualOldRecordRootedLinearMap432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    Cochain N.val→ₗ[ℝ]ℝ:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  actualOldRootedBondLinearMap432 WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J))

theorem actualOldRecordRootedLinearMapApply432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:Cochain N.val):
    actualOldRecordRootedLinearMap432 D a=actualFirstRecordRootedBondLinear432 D a:=by
  unfold actualOldRecordRootedLinearMap432 actualFirstRecordRootedBondLinear432
  rw [actualOldRootedBondLinearMapApply432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRecordRootedLinearMapApply432
#print axioms Step17Source.Occupied.Marked.actualOldCurlLinearMapApply432
