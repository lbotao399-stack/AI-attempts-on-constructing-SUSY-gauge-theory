import ActualPortAuxBlockBerezinFactor432
import ActualPortTargetReferenceNonzero432
import ActualPortAuxPhysicalWordComplete432

/-! The fixed auxiliary Berezin normalization on the actual doubled
exterior coordinate space. The concatenation of the two top bases is
a genuine basis on the sum, so its orientation is nonzero. The signed
fixed charge reference then produces one globally cancellable scalar. -/
namespace Paper
open YM YM.CF Matrix Module
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortAuxBzBlockTopNonzero432:
    actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432≠0:=by
  letI : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
  let k:=Fintype.card n
  let e0:=Fintype.equivFin n
  let e:(n⊕n)≃Fin (k+k):=(e0.sumCongr e0).trans finSumFinEquiv
  let b:Module.Basis (Fin k) ℂ (n→ℂ):=actualPortAuxTopVector432
  let b2:Module.Basis (Fin (k+k)) ℂ ((n⊕n)→ℂ):=(Pi.basisFun ℂ (n⊕n)).reindex e
  have hv:Fin.append (actualPortAuxFirstLin432 ∘ b) (actualPortAuxSecondLin432 ∘ b)=b2:=by
    funext i
    obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective i
    cases j with
    | inl j=>
      have he:e.symm (finSumFinEquiv (Sum.inl j))=Sum.inl (e0.symm j):=by
        change (e0.sumCongr e0).symm (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))=_
        rw [Equiv.symm_apply_apply];rfl
      simp only [b2,Module.Basis.reindex_apply]
      rw [he,finSumFinEquiv_apply_left,Fin.append_left]
      funext z
      cases z <;> simp [b,e0,actualPortAuxTopVector432,actualPortAuxFirstLin432,Pi.basisFun_apply,Pi.single_apply]
    | inr j=>
      have he:e.symm (finSumFinEquiv (Sum.inr j))=Sum.inr (e0.symm j):=by
        change (e0.sumCongr e0).symm (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))=_
        rw [Equiv.symm_apply_apply];rfl
      simp only [b2,Module.Basis.reindex_apply]
      rw [he,finSumFinEquiv_apply_right,Fin.append_right]
      funext z
      cases z <;> simp [b,e0,actualPortAuxTopVector432,actualPortAuxSecondLin432,Pi.basisFun_apply,Pi.single_apply]
  have hsize:Fintype.card (n⊕n)=k+k:=by simp [k,Fintype.card_sum]
  unfold actualPortAuxBzPair432 actualPortAuxTop432 actualPortAuxFirstAlg432 actualPortAuxSecondAlg432
  rw [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.ιMulti_mul_ιMulti]
  change actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ (k+k)
    (Fin.append (actualPortAuxFirstLin432 ∘ b) (actualPortAuxSecondLin432 ∘ b)))≠0
  rw [hv]
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos hsize,←Module.Basis.det_reindex']
  exact (Module.Basis.isUnit_det _ b2).ne_zero

theorem actualPortAuxBlockSecondIntegral432(A B:Op n)(O:actualPortGrass432 n):
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*actualPortAuxSecondAlg432 O)=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 A))*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B*O):=by
  rw [actualPortAuxBlockGaussianProduct432,mul_assoc,←map_mul]
  exact actualPortAuxBzPairFactor432 (actualPortGrassGaussian432 A) (actualPortGrassGaussian432 B*O)

theorem actualPortAuxBlockSecondLinLiteral432:
    actualPortAuxSecondLin432 (n:=n)=actualPortLambdaLinear432 (n:=n):=by
  ext x i
  cases i <;> rfl

end
end Paper
#print axioms Paper.actualPortAuxBzBlockTopNonzero432
#print axioms Paper.actualPortAuxBlockSecondIntegral432
#print axioms Paper.actualPortAuxBlockSecondLinLiteral432

namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

theorem actualPortAuxNegativePhysicalReference432:
    actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N))≠0:=by
  apply actualPortReferenceUnitaryNonzero432
  · constructor
    · ext i j
      have h:=congrFun (congrFun (actualPortTargetSpinChargeUnitary432 N).1 i) j
      by_cases hij:i=j
      · simpa only [actualPortAuxPhysicalCharge432,star_neg,neg_mul_neg,Matrix.one_apply,if_pos hij] using h
      · simpa only [actualPortAuxPhysicalCharge432,star_neg,neg_mul_neg,Matrix.one_apply,if_neg hij] using h
    · ext i j
      have h:=congrFun (congrFun (actualPortTargetSpinChargeUnitary432 N).2 i) j
      by_cases hij:i=j
      · simpa only [actualPortAuxPhysicalCharge432,star_neg,neg_mul_neg,Matrix.one_apply,if_pos hij] using h
      · simpa only [actualPortAuxPhysicalCharge432,star_neg,neg_mul_neg,Matrix.one_apply,if_neg hij] using h
  · rw [transpose_neg,actualPortAuxPhysicalSkew432]

theorem actualPortAuxPhysicalOrdinarySeparated432:
    ∃ρ:ℂ,ρ≠0 ∧ ∀ (B:Op (AuxTx432 N))(V:TargetNativeGaugeField (N*2))
      (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (w:List (Site N×ActualPortFieldLight432)),(w.map Prod.fst).Nodup→
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B)*
          actualPortAuxPreWord432 V Z w)=
      ρ*actualPortBerezinLight432 (actualPortGrassGaussian432 B*actualPortTargetWord432 V Z w):=by
  refine ⟨actualPortAuxBzPair432 (actualPortAuxTop432 (n:=AuxTx432 N)) actualPortAuxTop432 *
    actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N)),
    mul_ne_zero actualPortAuxBzBlockTopNonzero432 actualPortAuxNegativePhysicalReference432,?_⟩
  intro B V Z w h
  rw [actualPortAuxPhysicalWordComplete432 B V Z w h]
  unfold actualPortAuxEvalNativeCore432
  rw [←actualPortAuxBlockSecondLinLiteral432]
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-actualPortAuxPhysicalCharge432 N) 0 0 B)*
    actualPortAuxSecondAlg432 (actualPortTargetWord432 V Z w))=_
  exact actualPortAuxBlockSecondIntegral432 _ _ _
end
end Paper
#print axioms Paper.actualPortAuxNegativePhysicalReference432
#print axioms Paper.actualPortAuxPhysicalOrdinarySeparated432
