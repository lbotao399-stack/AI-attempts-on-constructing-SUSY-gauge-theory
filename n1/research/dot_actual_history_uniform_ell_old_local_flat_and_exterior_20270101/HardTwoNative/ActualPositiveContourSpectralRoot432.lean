import ActualPositiveContourScalarRoot432
import ActualHistoryUniformContourDet432

/-! Exact spectral evaluation of the literal actual positive
contour root. Finite spectral components are integrated once;
no unrelated matrix square root or Gram hypothesis. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory
open scoped Matrix BigOperators Interval

def actualPositiveContourPhase432 (t:ℝ):ℂ:=
  Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))

def actualPositiveContourZ432 (m M t:ℝ):ℂ:=
  (((m+M)/2:ℝ):ℂ)+((M/2:ℝ):ℂ)*actualPositiveContourPhase432 t

theorem actualPositiveContourZDistance432 (m M t:ℝ)(hM:0≤M):
    ‖actualPositiveContourZ432 m M t-(((m+M)/2:ℝ):ℂ)‖=M/2:=by
  unfold actualPositiveContourZ432 actualPositiveContourPhase432
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp]
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.exp_zero,mul_one]

theorem actualPositiveContourZRePositive432 (m M t:ℝ)(hm:0<m)(hM:m≤M):
    0<(actualPositiveContourZ432 m M t).re:=by
  have h:=Complex.abs_re_le_norm
    (actualPositiveContourZ432 m M t-(((m+M)/2:ℝ):ℂ))
  rw [actualPositiveContourZDistance432 m M t (hm.le.trans hM)] at h
  simp only [Complex.sub_re,Complex.ofReal_re] at h
  linarith [(abs_le.mp h).1]

theorem actualPositiveContourZSubNonzero432 (m M lam t:ℝ)(hm:0<m)(h₁:m≤lam)(h₂:lam≤M):
    actualPositiveContourZ432 m M t-(lam:ℂ)≠0:=by
  intro hz
  have h:=actualPositiveContourZDistance432 m M t (hm.le.trans (h₁.trans h₂))
  rw [sub_eq_zero.mp hz,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  have hdist:|lam-(m+M)/2|≤(M-m)/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

def actualPositiveContourScalarIntegrand432 (m M lam t:ℝ):ℂ:=
  Complex.exp (Complex.log (actualPositiveContourZ432 m M t)/2)*
    (actualPositiveContourZ432 m M t-(lam:ℂ))⁻¹*
    ((M/2:ℝ):ℂ)*actualPositiveContourPhase432 t

theorem actualPositiveContourScalarIntegrandContinuous432 (m M lam:ℝ)
    (hm:0<m)(h₁:m≤lam)(h₂:lam≤M):
    Continuous (actualPositiveContourScalarIntegrand432 m M lam):=by
  have hZ:Continuous (actualPositiveContourZ432 m M):=by
    unfold actualPositiveContourZ432 actualPositiveContourPhase432; fun_prop
  have hP:Continuous actualPositiveContourPhase432:=by unfold actualPositiveContourPhase432; fun_prop
  have hLog:Continuous (fun t=>Complex.log (actualPositiveContourZ432 m M t)):=by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact hZ.continuousAt.clog (Complex.mem_slitPlane_iff.mpr
      (Or.inl (actualPositiveContourZRePositive432 m M t hm (h₁.trans h₂))))
  have hInverse:Continuous (fun t=>(actualPositiveContourZ432 m M t-(lam:ℂ))⁻¹):=
    (hZ.sub continuous_const).inv₀ (actualPositiveContourZSubNonzero432 m M lam · hm h₁ h₂)
  unfold actualPositiveContourScalarIntegrand432
  exact (((Complex.continuous_exp.comp (hLog.div_const 2)).mul hInverse).mul continuous_const).mul hP

/-- Resolvent in the literal physical eigenbasis, using only the
true matrix inverse and nonzero eigenvalue differences. -/
theorem actualContourResolventSpectral432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:A.IsHermitian)(z:ℂ)
    (hz:∀i,z-(hA.eigenvalues i:ℂ)≠0):
    (z • (1:Matrix K K ℂ)-A)⁻¹=
      (hA.eigenvectorUnitary:Matrix K K ℂ)*
      Matrix.diagonal (fun i=>(z-(hA.eigenvalues i:ℂ))⁻¹)*
      star (hA.eigenvectorUnitary:Matrix K K ℂ):=by
  let U:Matrix K K ℂ:=hA.eigenvectorUnitary
  have hUU:U*star U=1:=Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hU'U:star U*U=1:=Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hSpec:A=U*Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))*star U:=by
    exact hA.spectral_theorem
  have hZI:U*Matrix.diagonal (fun _=>z)*star U=z • (1:Matrix K K ℂ):=by
    have hD:Matrix.diagonal (fun _:K=>z)=z • (1:Matrix K K ℂ):=by
      ext i j
      by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
    rw [hD,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hUU]
  have hMat:z • (1:Matrix K K ℂ)-A=U*Matrix.diagonal (fun i=>z-(hA.eigenvalues i:ℂ))*star U:=by
    calc
      _ = U*Matrix.diagonal (fun _:K=>z)*star U - U*Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))*star U := congrArg₂ (·-·) hZI.symm hSpec
      _ = _ := by
        rw [←sub_mul,←mul_sub]
        congr 2
        ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,h]
  rw [hMat]
  apply Matrix.inv_eq_right_inv
  have hD:Matrix.diagonal (fun i=>z-(hA.eigenvalues i:ℂ))*
      Matrix.diagonal (fun i=>(z-(hA.eigenvalues i:ℂ))⁻¹)=1:=by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h,hz]
  calc
    _=U*(Matrix.diagonal (fun i=>z-(hA.eigenvalues i:ℂ))*
       (star U*U)*Matrix.diagonal (fun i=>(z-(hA.eigenvalues i:ℂ))⁻¹))*star U:=by noncomm_ring
    _=1:=by rw [hU'U,Matrix.mul_one,hD,Matrix.mul_one,hUU]

/-- The original contour (entry integral) really is the positive
Hermitian spectral root. This is the actual square identity
supplier for J*J=Hmod, not an independent positive root. -/
theorem actualPositiveContourRootSpectral432 {K:Type}[Fintype K][DecidableEq K]
    (m M:ℝ)(B:HistMomentum→Matrix K K ℂ)(p:HistMomentum)
    (hm:0<m)(hA:(B p).IsHermitian)
    (hLow:∀i,m≤hA.eigenvalues i)(hHigh:∀i,hA.eigenvalues i≤M):
    actualPositiveContourRoot m M B p=
      (hA.eigenvectorUnitary:Matrix K K ℂ)*
      Matrix.diagonal (fun i=>(Real.sqrt (hA.eigenvalues i):ℂ))*
      star (hA.eigenvectorUnitary:Matrix K K ℂ):=by
  let U:Matrix K K ℂ:=hA.eigenvectorUnitary
  ext a b
  have hEq:
      actualPositiveContourRoot m M B p a b=
      ∫ t in (0:ℝ)..1,∑i:K,
        (U a i*star U i b)*
          actualPositiveContourScalarIntegrand432 m M (hA.eigenvalues i) t:=by
    unfold actualPositiveContourRoot
    apply intervalIntegral.integral_congr
    intro t ht
    have hR:=actualContourResolventSpectral432 (B p) hA (actualPositiveContourZ432 m M t)
      (fun i=>actualPositiveContourZSubNonzero432 m M (hA.eigenvalues i) t hm (hLow i) (hHigh i))
    change Complex.exp (Complex.log (actualPositiveContourZ432 m M t)/2)*
      (((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p)⁻¹ a b)*
      ((M/2:ℝ):ℂ)*actualPositiveContourPhase432 t=_
    rw [hR]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,actualPositiveContourScalarIntegrand432]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hEq,intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    change (U a i*star U i b)*actualPositiveContourScalar432 m M (hA.eigenvalues i)=_
    rw [actualPositiveContourScalarOfReal432 m M _ hm (hLow i) (hHigh i)]
    ring
  · intro i _
    exact ((actualPositiveContourScalarIntegrandContinuous432 m M _ hm (hLow i) (hHigh i)).const_mul
      (U a i*star U i b)).intervalIntegrable _ _

theorem actualPositiveContourRootGram432 {K:Type}[Fintype K][DecidableEq K]
    (m M:ℝ)(B:HistMomentum→Matrix K K ℂ)(p:HistMomentum)
    (hm:0<m)(hA:(B p).IsHermitian)
    (hLow:∀i,m≤hA.eigenvalues i)(hHigh:∀i,hA.eigenvalues i≤M):
    star (actualPositiveContourRoot m M B p)*actualPositiveContourRoot m M B p=B p:=by
  rw [actualPositiveContourRootSpectral432 m M B p hm hA hLow hHigh]
  let U:Matrix K K ℂ:=hA.eigenvectorUnitary
  let D:=Matrix.diagonal (fun i=>(Real.sqrt (hA.eigenvalues i):ℂ))
  have hU:star U*U=1:=Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD:star D=D:=by
    ext i j
    by_cases h:i=j <;> simp [D,Matrix.star_apply,Matrix.diagonal_apply,h,eq_comm]
  have hDD:D*D=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)):=by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      simp only [Matrix.diagonal_apply,if_true]
      rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (hm.le.trans (hLow i))]
    · simp [Matrix.diagonal_apply,h]
  change star (U*D*star U)*(U*D*star U)=B p
  simp only [star_mul,star_star,hD]
  calc
    _=U*(D*(star U*U)*D)*star U:=by noncomm_ring
    _=U*Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))*star U:=by rw [hU,Matrix.mul_one,hDD]
    _=B p:=hA.spectral_theorem.symm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPositiveContourRootGram432
