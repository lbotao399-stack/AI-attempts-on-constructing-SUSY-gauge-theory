import XuGap.ActualGroundUnitaryExtensionUnique
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

theorem actualCommonGraph_one:
    GraphComm S.resolution.dense (F.fields univ) (1:H→L[ℂ]H):=by
  intro B hB
  rw [←ContinuousLinearMap.star_eq_adjoint,star_one]
  constructor <;> intro x y h <;> exact h

theorem actualCommonGraph_mul (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):
    GraphComm S.resolution.dense (F.fields univ) (X*Y):=by
  intro B hB
  rw [←ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint]
  constructor
  · intro x y h
    exact (hX B hB).1 _ _ ((hY B hB).1 _ _ h)
  · intro x y h
    exact (hY B hB).2 _ _ ((hX B hB).2 _ _ h)

theorem actualCommonGraph_adjoint (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X):
    GraphComm S.resolution.dense (F.fields univ) (ContinuousLinearMap.adjoint X):=by
  intro B hB
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact (hX B hB).symm

theorem actualCommonGraph_add (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):
    GraphComm S.resolution.dense (F.fields univ) (X+Y):=by
  intro B hB
  rw [←ContinuousLinearMap.star_eq_adjoint,star_add,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint]
  constructor
  · intro x y h
    exact Submodule.add_mem _ ((hX B hB).1 _ _ h) ((hY B hB).1 _ _ h)
  · intro x y h
    exact Submodule.add_mem _ ((hX B hB).2 _ _ h) ((hY B hB).2 _ _ h)

theorem actualCommonGraph_smul (c:ℂ) (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X):
    GraphComm S.resolution.dense (F.fields univ) (c•X):=by
  intro B hB
  rw [←ContinuousLinearMap.star_eq_adjoint,star_smul,ContinuousLinearMap.star_eq_adjoint]
  constructor
  · intro x y h
    exact Submodule.smul_mem _ c ((hX B hB).1 _ _ h)
  · intro x y h
    exact Submodule.smul_mem _ _ ((hX B hB).2 _ _ h)

#print axioms XuGap.actualCommonGraph_one
#print axioms XuGap.actualCommonGraph_mul
#print axioms XuGap.actualCommonGraph_adjoint
#print axioms XuGap.actualCommonGraph_add
#print axioms XuGap.actualCommonGraph_smul
end XuGap
