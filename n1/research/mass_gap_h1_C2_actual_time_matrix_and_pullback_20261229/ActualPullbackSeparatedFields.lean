import XuGap.TimeWord
import XuGap.PointOperators
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {D D' H:Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (e:D≃ₗ[ℂ]D') (E:EnergyPieces D' H)
def actualPullbackEnergyPieces:EnergyPieces D H where
  piece j:=(E.piece j).comp e.toLinearMap
  sep u h:=by apply e.injective;rw [map_zero];exact E.sep _ h
  rapid p u:=E.rapid p (e u)
def actualPullbackCore (A:Module.End ℂ D'):Module.End ℂ D:=
  e.symm.toLinearMap.comp (A.comp e.toLinearMap)
theorem actualPullbackCore_apply (A:Module.End ℂ D') (v:D):
    e (actualPullbackCore e A v)=A (e v):=by simp [actualPullbackCore]
theorem actualPullbackCore_mul (A B:Module.End ℂ D'):
    actualPullbackCore e (A*B)=actualPullbackCore e A*actualPullbackCore e B:=by ext v;simp [actualPullbackCore]
theorem actualPullbackCore_smul (c:ℂ) (A:Module.End ℂ D'):
    actualPullbackCore e (c • A)=c • actualPullbackCore e A:=by ext v;simp [actualPullbackCore]
theorem actualPullbackCore_one:actualPullbackCore e (1:Module.End ℂ D')=1:=by ext v;simp [actualPullbackCore]
def actualPullbackCoreLinear:Module.End ℂ D'→ₗ[ℂ]Module.End ℂ D where
  toFun:=actualPullbackCore e
  map_add' A B:=by ext v;simp [actualPullbackCore]
  map_smul' c A:=actualPullbackCore_smul e c A
def actualPullbackEnergyInput {n:ℕ} (a:EnergyInput E n):EnergyInput (actualPullbackEnergyPieces e E) n where
  includeBand:=e.symm.toLinearMap.comp a.includeBand
  outside k hk v:=by change E.piece k (e (e.symm (a.includeBand v)))=0;rw [e.apply_symm_apply];exact a.outside k hk v
  contract k v:=by change ‖E.piece k (e (e.symm (a.includeBand v)))‖≤‖v‖;rw [e.apply_symm_apply];exact a.contract k v
theorem actualPullbackEnergyPieces_read (n:ℕ) (v:D):
    (actualPullbackEnergyPieces e E).read n v=E.read n (e v):=by
  rw [EnergyPieces.read,EnergyPieces.read,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl
variable {m:ℕ} {C:ℝ}
def actualPullbackTimeField (T:TimeField E m C):TimeField (actualPullbackEnergyPieces e E) m C where
  nonneg:=T.nonneg
  smear:=(actualPullbackCoreLinear e).comp T.smear
  flow:=T.flow
  unit:=T.unit
  block:=T.block
  cont:=T.cont
  point:=T.point
  derivative:=T.derivative
  resolve:=fun f u j=>by
    change Tendsto (fun n=>∑ k∈Finset.range n,(∫ t,f t • T.block j k t) (E.piece k (e u))) atTop
      (𝓝 (E.piece j (e (actualPullbackCore e (T.smear f) u))))
    rw [actualPullbackCore_apply]
    exact T.resolve f (e u) j
theorem actualPullbackTimeField_spectral (T:TimeField E m C) (h:T.Spectral):
    (actualPullbackTimeField e E T).Spectral:=h
variable {ι:Type*} {b:ContDiffBump (0:ℝ)}
def actualPullbackSeparatedFields (T:SeparatedFields ι E m C b):SeparatedFields ι (actualPullbackEnergyPieces e E) m C b where
  field:=fun i=>actualPullbackTimeField e E (T.field i)
  odd:=T.odd
  spectral:=fun i=>actualPullbackTimeField_spectral e E (T.field i) (T.spectral i)
  commute:=fun i j hij f g hf hg=>by
    change actualPullbackCore e ((T.field i).smear f)*actualPullbackCore e ((T.field j).smear g)=
      gradePhase (T.odd i) (T.odd j) • (actualPullbackCore e ((T.field j).smear g)*actualPullbackCore e ((T.field i).smear f))
    rw [←actualPullbackCore_mul,←actualPullbackCore_mul,←actualPullbackCore_smul,T.commute i j hij f g hf hg]
#print axioms XuGap.actualPullbackCore_apply
#print axioms XuGap.actualPullbackCore_mul
#print axioms XuGap.actualPullbackCore_smul
#print axioms XuGap.actualPullbackCore_one
#print axioms XuGap.actualPullbackCoreLinear
#print axioms XuGap.actualPullbackEnergyPieces_read
#print axioms XuGap.actualPullbackTimeField
#print axioms XuGap.actualPullbackTimeField_spectral
#print axioms XuGap.actualPullbackSeparatedFields
end XuGap
