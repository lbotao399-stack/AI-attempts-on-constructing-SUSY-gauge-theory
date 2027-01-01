import ActualPortAuxFullShear432
import ActualPortAuxBlockGaussianProduct432
import ActualPortMarkedAuxCore432
/-! Direct exact centered-source mass identity in the already actual
PRE sigma representation, from original Words(4)/local mass source:
mass changes only the PRE upper-left block. A diagonal det-one
congruence with a²(1−m)=1 and ab=1 gives affine mass kernel.
This removes the need for a physical D inverse, analytic branch
or rank selection in the mass source transfer. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortCenteredPreMass432(C B:Op n)(m:ℂ):Op (n⊕n):=
  fromBlocks (-(1-m) • C) C C (B-C)
def actualPortCenteredPreScale432(a b:ℂ):Op (n⊕n):=
  fromBlocks (a • (1:Op n)) 0 0 (b • (1:Op n))

theorem actualPortCenteredPreMassAdd432(C B:Op n)(m:ℂ):
    actualPortAuxPreKernel432 C B+fromBlocks (m • C) 0 0 (0:Op n)=
      actualPortCenteredPreMass432 C B m:=by
  unfold actualPortAuxPreKernel432 actualPortCenteredPreMass432
  rw [fromBlocks_add]
  congr 1 <;> simp [neg_sub,sub_eq_add_neg,add_smul,neg_smul,one_smul] <;> module

theorem actualPortCenteredPreScaleTranspose432(a b:ℂ):
    (actualPortCenteredPreScale432 (n:=n) a b)ᵀ=actualPortCenteredPreScale432 a b:=by
  simp [actualPortCenteredPreScale432,fromBlocks_transpose,transpose_smul]

theorem actualPortCenteredPreScaleDet432(a b:ℂ)(hab:a*b=1):
    det (actualPortCenteredPreScale432 (n:=n) a b)=1:=by
  unfold actualPortCenteredPreScale432
  rw [det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,det_smul,det_one,mul_one,←mul_pow,hab,one_pow]

theorem actualPortCenteredPreMassKernel432(C B:Op n)(m a b:ℂ)
    (ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1):
    (actualPortCenteredPreScale432 (n:=n) a b)ᵀ*
      actualPortCenteredPreMass432 C B m*actualPortCenteredPreScale432 a b=
      actualPortAuxPreKernel432 C ((1-m) • B+m • C):=by
  rw [actualPortCenteredPreScaleTranspose432]
  unfold actualPortCenteredPreScale432 actualPortCenteredPreMass432 actualPortAuxPreKernel432
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero,smul_smul]
  congr 1
  · have h₀:a * (-(1-m) * a)= -1:=by linear_combination -ha
    rw [h₀,neg_one_smul]
  · rw [show b*a=1 by rw [mul_comm,hab],one_smul]
  · simp only [smul_zero,zero_add,smul_smul,hab,one_smul]
  · rw [hb]
    module

theorem actualPortCenteredPreScaleSource432(a b:ℂ)(hab:a*b=1)(O:actualPortGrass432 n):
    ExteriorAlgebra.map (actualPortCenteredPreScale432 (n:=n) a b).toLin'
      (actualPortAuxFirstAlg432 (ExteriorAlgebra.map (b • (1:Op n)).toLin' O))=
      actualPortAuxFirstAlg432 O:=by
  have h:((ExteriorAlgebra.map (actualPortCenteredPreScale432 (n:=n) a b).toLin').comp
      (actualPortAuxFirstAlg432.comp (ExteriorAlgebra.map (b • (1:Op n)).toLin')))=
      (actualPortAuxFirstAlg432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n)):=by
    apply ExteriorAlgebra.hom_ext
    ext i
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι,actualPortAuxFirstAlg432]
    congr 1
    funext j
    cases j with
    | inl j =>
      simp [actualPortAuxFirstLin432,actualPortCenteredPreScale432,Matrix.toLin'_apply,
        Matrix.mulVec,Fintype.sum_sum_type,Matrix.smul_apply,Matrix.one_apply,hab,Pi.single_apply,
        mul_assoc,show b*a=1 by rw [mul_comm,hab]]
    | inr j =>
      simp [actualPortAuxFirstLin432,actualPortCenteredPreScale432,Matrix.toLin'_apply,
        Matrix.mulVec,Fintype.sum_sum_type,Matrix.smul_apply,Matrix.one_apply,Pi.single_apply]
  exact congrArg (fun F:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n)=>F O) h

theorem actualPortCenteredPreMassGaussian432(C B:Op n)(m:ℂ):
    actualPortGrassGaussian432 (actualPortCenteredPreMass432 C B m)=
      actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
      actualPortAuxFirstAlg432 (actualPortGrassGaussian432 (m • C)):=by
  rw [←actualPortCenteredPreMassAdd432,actualPortGrassGaussianAdd432,actualPortAuxBlockGaussianProduct432]
  have h0:actualPortGrassGaussian432 (0:Op n)=1:=by
    unfold actualPortGrassGaussian432
    rw [actualPortAuxFormZero432]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hn;simp [zero_pow hn]
    · simp
  rw [h0,map_one,mul_one]

theorem actualPortCenteredPreMassAllSources432(C B:Op n)(m a b:ℂ)
    (ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1)(O:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
      (actualPortAuxFirstAlg432 (actualPortGrassGaussian432 (m • C))*
        actualPortAuxFirstAlg432 (ExteriorAlgebra.map (b • (1:Op n)).toLin' O)))=
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C ((1-m) • B+m • C))*actualPortAuxFirstAlg432 O):=by
  rw [←mul_assoc,←actualPortCenteredPreMassGaussian432]
  let S:Op (n⊕n):=actualPortCenteredPreScale432 a b
  have hm:Sᵀ*actualPortCenteredPreMass432 C B m*S=
      actualPortAuxPreKernel432 C ((1-m) • B+m • C):=actualPortCenteredPreMassKernel432 C B m a b ha hb hab
  have hs:Sᵀ=S:=actualPortCenteredPreScaleTranspose432 a b
  have he:=actualPortBerezinMapApply432 S.toLin'
    (actualPortGrassGaussian432 (actualPortCenteredPreMass432 C B m)*
      actualPortAuxFirstAlg432 (ExteriorAlgebra.map (b • (1:Op n)).toLin' O))
  have hk:S*actualPortCenteredPreMass432 C B m*Sᵀ=
      actualPortAuxPreKernel432 C ((1-m) • B+m • C):=by
    rw [hs]
    simpa only [hs] using hm
  rw [LinearMap.det_toLin',show det S=1 from actualPortCenteredPreScaleDet432 a b hab,one_mul,
    map_mul] at he
  have hg:ExteriorAlgebra.map S.toLin' (actualPortGrassGaussian432 (actualPortCenteredPreMass432 C B m))=
      actualPortGrassGaussian432 (S*actualPortCenteredPreMass432 C B m*Sᵀ):=by
    convert actualPortGrassMapGaussian432 S (actualPortCenteredPreMass432 C B m) using 1
    congr 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _
  rw [hg,hk] at he
  -- exact same PRE source scale and common orientation
  rw [actualPortCenteredPreScaleSource432 a b hab] at he
  exact he.symm

end
end Paper
#print axioms Paper.actualPortCenteredPreMassAdd432
#print axioms Paper.actualPortCenteredPreScaleDet432
#print axioms Paper.actualPortCenteredPreMassKernel432
#print axioms Paper.actualPortCenteredPreScaleSource432
#print axioms Paper.actualPortCenteredPreMassAllSources432
