import ActualOldSharpRawCurrentRowsTranslate432

/-! Exact raw microscopic curvatureSpin intertwining under
a signed axis permutation, with original physical clover
curvature and gamma-bivector labels. Actual R chosen from
existing native spin generators, NOT arbitrary new spin
convention. No fit normalization. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldGammaBivectorIntertwine432
    (R:Matrix (Fin 4) (Fin 4) ℂ)(p:Equiv.Perm (Fin 4))(s:Fin 4→ℝ)
    (hR:∀i,R*gammaSpin (p i)=(s i:ℂ) • (gammaSpin i*R))(i j:Fin 4):
    R*gammaBivector (p i) (p j)=((s i*s j:ℝ):ℂ) • (gammaBivector i j*R):=by
  have hmul(a b:Fin 4):
      R*(gammaSpin (p a)*gammaSpin (p b))=((s a*s b:ℝ):ℂ) • (gammaSpin a*gammaSpin b*R):=by
    rw [←Matrix.mul_assoc,hR a,smul_mul_assoc,Matrix.mul_assoc,hR b,mul_smul_comm]
    simp [smul_smul,Matrix.mul_assoc]
  unfold gammaBivector
  rw [mul_smul_comm,mul_sub,hmul i j,hmul j i]
  simp [mul_comm (s j) (s i),smul_sub,sub_mul,smul_mul_assoc,smul_smul,
    mul_comm (1/2:ℂ)]

theorem actualOldCurvatureSpinIntertwine432(U W:Config n)(x y:Site n)(a:Fin 3)
    (R:Matrix (Fin 4) (Fin 4) ℂ)(p:Equiv.Perm (Fin 4))(s:Fin 4→ℝ)
    (hF:∀i j,i≠j→curvatureCoord W x i j a=s i*s j*curvatureCoord U y (p i) (p j) a)
    (hR:∀i,R*gammaSpin (p i)=(s i:ℂ) • (gammaSpin i*R)):
    R*curvatureSpin U y a=curvatureSpin W x a*R:=by
  unfold curvatureSpin
  rw [mul_smul_comm,smul_mul_assoc]
  rw [show (∑i:Fin 4,∑j:Fin 4,(curvatureCoord U y i j a:ℂ) • gammaBivector i j)=
      ∑i:Fin 4,∑j:Fin 4,(curvatureCoord U y (p i) (p j) a:ℂ) • gammaBivector (p i) (p j)
      by simp_rw [Equiv.sum_comp p]]
  simp only [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:i=j
  · subst j
    simp [gammaBivector]
  · rw [actualOldGammaBivectorIntertwine432 R p s hR i j,hF i j h]
    simp [smul_smul,mul_assoc,mul_left_comm,mul_comm]

theorem actualOldReflectionSpinGamma432(μ i:Fin 4):
    reflectSpin (clifford μ)*gammaSpin i=
      (actualOldMirrorAxisSign432 μ i:ℂ) • (gammaSpin i*reflectSpin (clifford μ)):=by
  by_cases h:i=μ
  · subst i
    unfold actualOldMirrorAxisSign432
    simp only [if_pos rfl,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
    rw [reflectSpin]
    change (Complex.I • (gradingSpin*gammaSpin μ))*gammaSpin μ=
      -(gammaSpin μ*(Complex.I • (gradingSpin*gammaSpin μ)))
    rw [smul_mul_assoc,mul_smul_comm,←Matrix.mul_assoc (gammaSpin μ),grading_gamma,
      neg_mul]
    simp [Matrix.mul_assoc]
  · unfold actualOldMirrorAxisSign432
    simp only [h,if_false,Complex.ofReal_one,one_smul]
    rw [reflectSpin,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,gamma_cliff μ i h.symm,
      mul_neg,←Matrix.mul_assoc,grading_gamma,neg_mul,neg_neg,Matrix.mul_assoc]

theorem actualOldExchangeSpinGamma432{i j:Fin 4}(h:i≠j)(k:Fin 4):
    reflectSpin (bisector h)*gammaSpin (Equiv.swap i j k)=
      gammaSpin k*reflectSpin (bisector h):=by
  rw [reflectSpin,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,bisector_gamma h k,
    mul_neg,←Matrix.mul_assoc,grading_gamma,neg_mul,neg_neg,Matrix.mul_assoc]

theorem actualOldCurvatureSpinReflectIntertwine432(U:Config n)(x:Site n)(μ:Fin 4)(a:Fin 3):
    reflectSpin (clifford μ)*curvatureSpin U (reverseSite μ x) a=
      curvatureSpin (mirrored μ U) x a*reflectSpin (clifford μ):=
  actualOldCurvatureSpinIntertwine432 U (mirrored μ U) x (reverseSite μ x) a
    (reflectSpin (clifford μ)) (Equiv.refl _) (actualOldMirrorAxisSign432 μ)
    (fun i j h=>actualOldCurvatureCoordReflect432 U x i j μ h a)
    (actualOldReflectionSpinGamma432 μ)

theorem actualOldCurvatureSpinExchangeIntertwine432(U:Config n)(x:Site n){i j:Fin 4}
    (h:i≠j)(a:Fin 3):
    reflectSpin (bisector h)*curvatureSpin U (relabel (Equiv.swap i j) x) a=
      curvatureSpin (renameLinks (Equiv.swap i j) U) x a*reflectSpin (bisector h):=by
  apply actualOldCurvatureSpinIntertwine432 U _ x _ a _ (Equiv.swap i j) (fun _=>1)
  · intro a' b' _
    simpa using actualOldCurvatureCoordRename432 (Equiv.swap i j) U x a' b' a
  · intro k
    simpa using actualOldExchangeSpinGamma432 h k

end
end XuGap
