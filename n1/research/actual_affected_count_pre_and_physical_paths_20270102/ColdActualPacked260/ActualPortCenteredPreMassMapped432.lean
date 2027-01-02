import ActualPortCenteredPreMassScale432
/-! Mapped source version of the det-one PRE mass congruence: the
literal first-copy polynomial multiplicativity pays the only rewrite. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 500000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortCenteredPreMassMapped432(C B:Op n)(m a b:ℂ)
    (ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1)(O:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
      actualPortAuxFirstAlg432 (actualPortGrassGaussian432 (m • C)*
        ExteriorAlgebra.map (b • (1:Op n)).toLin' O))=
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C ((1-m) • B+m • C))*actualPortAuxFirstAlg432 O):=by
  have hm : actualPortAuxFirstAlg432 (actualPortGrassGaussian432 (m • C)*
        ExteriorAlgebra.map (b • (1:Op n)).toLin' O)=
      actualPortAuxFirstAlg432 (actualPortGrassGaussian432 (m • C))*
        actualPortAuxFirstAlg432 (ExteriorAlgebra.map (b • (1:Op n)).toLin' O):=
    map_mul actualPortAuxFirstAlg432 _ _
  rw [hm]
  exact actualPortCenteredPreMassAllSources432 C B m a b ha hb hab O
end
end Paper
#print axioms Paper.actualPortCenteredPreMassMapped432
