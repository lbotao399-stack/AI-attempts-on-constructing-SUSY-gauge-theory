import XuGap.ActualPullbackSeparatedFields
import XuGap.ActualSeparatedPointUniformBand
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {D D' H:Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (e:D≃ₗ[ℂ]D') (E:EnergyPieces D' H)
def actualPullbackPointForm (F:PointForm E):PointForm (actualPullbackEnergyPieces e E) where
  read x:={
    toFun:=fun u=>(F.read x (e u)).comp e.toLinearMap
    map_add':=by intro u v;ext w;simp
    map_smul':=by intro c u;ext w;simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,LinearMap.comp_apply] }
  continuous u v:=F.continuous (e u) (e v)
  m:=F.m
  C:=F.C
  nonneg:=F.nonneg
  block:=F.block
  growth:=F.growth
  resolve:=fun x u v=>F.resolve x (e u) (e v)
theorem actualPullbackPointForm_read (F:PointForm E) (x:Momentum) (u v:D):
    (actualPullbackPointForm e E F).read x u v=F.read x (e u) (e v):=rfl
variable [CompleteSpace H]
theorem actualPullbackPointForm_op (F:PointForm E) {n:ℕ} (a:EnergyInput E n) (x:Momentum):
    (actualPullbackPointForm e E F).op (actualPullbackEnergyInput e E a) (actualPullbackEnergyInput e E a) x=F.op a a x:=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [PointForm.op_element,PointForm.op_element,actualPullbackPointForm_read]
  simp [actualPullbackEnergyInput]
variable {ι:Type*} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
omit [CompleteSpace H] in
theorem actualPullbackSeparatedWord (T:SeparatedFields ι E m C b) (f:TimeTest) (l:List ι) (K:ℝ):
    (actualPullbackSeparatedFields e E T).word f l K=actualPullbackCore e (T.word f l K):=by
  induction l with
  | nil => simp [SeparatedFields.word,actualPullbackCore_one]
  | cons i l ih =>
    rw [SeparatedFields.word_cons,SeparatedFields.word_cons,Pi.mul_apply,Pi.mul_apply,ih,actualPullbackCore_mul]
    rfl
#print axioms XuGap.actualPullbackPointForm
#print axioms XuGap.actualPullbackPointForm_read
#print axioms XuGap.actualPullbackPointForm_op
#print axioms XuGap.actualPullbackSeparatedWord
end XuGap
