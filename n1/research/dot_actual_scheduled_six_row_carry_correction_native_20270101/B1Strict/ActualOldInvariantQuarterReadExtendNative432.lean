import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Proof-only invariant-submodule extension for ReadingFit.
The original actual physical arrays are not reprojected:
the auxiliary retraction fixes them pointwise. -/
noncomputable section
namespace ReadingFit
variable {X:Type*} [AddCommGroup X] [Module ℂ X]

def actualOldQuarterRetraction432 (T P:Module.End ℂ X):Module.End ℂ X:=
  (1/4:ℂ) • (P + T.comp (T.comp (T.comp (P.comp T))) +
    T.comp (T.comp (P.comp (T.comp T))) +
    T.comp (P.comp (T.comp (T.comp T))))

theorem actualOldQuarterRetraction_apply432 (T P:Module.End ℂ X)(x:X):
    actualOldQuarterRetraction432 T P x=
      (1/4:ℂ) • (P x + T (T (T (P (T x)))) +
        T (T (P (T (T x)))) + T (P (T (T (T x))))) := rfl

theorem actualOldQuarterRetraction_comm432 (T P:Module.End ℂ X)
    (hT:∀x,T (T (T (T x)))=x)(x:X):
    actualOldQuarterRetraction432 T P (T x)=T (actualOldQuarterRetraction432 T P x):=by
  simp only [actualOldQuarterRetraction_apply432,map_smul,map_add,hT]
  congr 1
  abel

theorem actualOldQuarterRetraction_mem432 (Y:Submodule ℂ X)(T P:Module.End ℂ X)
    (hT:∀x∈Y,T x∈Y)(hP:∀x,P x∈Y)(x:X):
    actualOldQuarterRetraction432 T P x∈Y:=by
  rw [actualOldQuarterRetraction_apply432]
  exact Y.smul_mem _ (Y.add_mem
    (Y.add_mem (Y.add_mem (hP _) (hT _ (hT _ (hT _ (hP _)))))
      (hT _ (hT _ (hP _)))) (hT _ (hP _)))

theorem actualOldQuarterRetraction_fix432 (Y:Submodule ℂ X)(T P:Module.End ℂ X)
    (hT:∀x∈Y,T x∈Y)(h4:∀x,T (T (T (T x)))=x)
    (hP:∀x∈Y,P x=x)(x:X)(hx:x∈Y):
    actualOldQuarterRetraction432 T P x=x:=by
  simp only [actualOldQuarterRetraction_apply432,hP x hx,
    hP _ (hT _ hx),hP _ (hT _ (hT _ hx)),
    hP _ (hT _ (hT _ (hT _ hx))),h4]
  rw [show x+x+x+x=(4:ℂ) • x by module,smul_smul]
  norm_num

/-- The genuine fixed subspace, with no quotient of physical array
coordinates. G is the actual root-colour action's indexing type. -/
def actualOldRootInvariantArray432 {G:Type*}(g:G→Module.End ℂ X):Submodule ℂ X where
  carrier:={x|∀k,g k x=x}
  zero_mem':=by simp
  add_mem':=by
    intro a b ha hb k
    rw [map_add,ha k,hb k]
  smul_mem':=by
    intro c a ha k
    rw [map_smul,ha k]

theorem actualOldRootInvariantArray_turn432 {G:Type*}(g:G→Module.End ℂ X)
    (T:Module.End ℂ X)(h:∀k x,g k (T x)=T (g k x)):
    ∀x∈actualOldRootInvariantArray432 g,T x∈actualOldRootInvariantArray432 g:=by
  intro x hx k
  exact (h k x).trans (congrArg T (hx k))

def actualOldArrayRetraction432(Y:Submodule ℂ X):Module.End ℂ X:=
  Y.subtype.comp (Y.projectionOnto (Classical.choose Y.exists_isCompl)
    (Classical.choose_spec Y.exists_isCompl))

theorem actualOldArrayRetraction_mem432(Y:Submodule ℂ X)(x:X):
    actualOldArrayRetraction432 Y x∈Y:=
  (Y.projectionOnto (Classical.choose Y.exists_isCompl) (Classical.choose_spec Y.exists_isCompl) x).property

theorem actualOldArrayRetraction_fix432(Y:Submodule ℂ X)(x:X)(hx:x∈Y):
    actualOldArrayRetraction432 Y x=x:=by
  unfold actualOldArrayRetraction432
  rw [LinearMap.comp_apply,Y.projectionOnto_apply_of_mem_left _ hx]
  rfl

def actualOldInvariantQuarterReadExtend432(Y:Submodule ℂ X)(T:Module.End ℂ X)
    (hT:∀x∈Y,T x∈Y):X→ₗ[ℂ]Y:=
  (actualOldQuarterRetraction432 T (actualOldArrayRetraction432 Y)).codRestrict Y
    (actualOldQuarterRetraction_mem432 Y T _ hT (actualOldArrayRetraction_mem432 Y))

theorem actualOldInvariantQuarterReadExtend_fix432(Y:Submodule ℂ X)(T:Module.End ℂ X)
    (hT:∀x∈Y,T x∈Y)(h4:∀x,T (T (T (T x)))=x)(x:Y):
    actualOldInvariantQuarterReadExtend432 Y T hT x=x:=by
  apply Subtype.ext
  exact actualOldQuarterRetraction_fix432 Y T _ hT h4 (actualOldArrayRetraction_fix432 Y) _ x.property

theorem actualOldInvariantQuarterReadExtend_comm432(Y:Submodule ℂ X)(T:Module.End ℂ X)
    (hT:∀x∈Y,T x∈Y)(h4:∀x,T (T (T (T x)))=x)(x:X):
    (actualOldInvariantQuarterReadExtend432 Y T hT (T x):X)=
      T (actualOldInvariantQuarterReadExtend432 Y T hT x:X):=
  actualOldQuarterRetraction_comm432 T _ h4 x

end ReadingFit
#print axioms ReadingFit.actualOldQuarterRetraction_comm432
#print axioms ReadingFit.actualOldQuarterRetraction_mem432
#print axioms ReadingFit.actualOldQuarterRetraction_fix432
#print axioms ReadingFit.actualOldRootInvariantArray_turn432
#print axioms ReadingFit.actualOldArrayRetraction_fix432
#print axioms ReadingFit.actualOldInvariantQuarterReadExtend_fix432
#print axioms ReadingFit.actualOldInvariantQuarterReadExtend_comm432
