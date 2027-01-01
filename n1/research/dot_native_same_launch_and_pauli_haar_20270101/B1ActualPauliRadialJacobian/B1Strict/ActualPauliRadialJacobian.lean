import ActualPauliExponential

/-! Exact three-dimensional radial map from Pauli Lie coordinates to
positive-hemisphere vector coordinates. Outside the center its actual
Frechet determinant is cos(r)*sinc(r)^2. At the center the continuous
sinc branch is explicit; the singleton has zero Lebesgue measure. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Matrix Real MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology

def lieOpenBall : Set P3 := {x | pauliRadius x<Real.pi/2}
def liePunctured : Set P3 := {x | 0<pauliRadius x ∧ pauliRadius x<Real.pi/2}
def vectorPunctured : Set P3 := {b | 0<pauliRadius b ∧ bSq b<1}

def radialMap (x : P3) : P3 := fun i=>(Real.sin (pauliRadius x)/pauliRadius x)*x i

theorem pauliRadius_continuous : Continuous pauliRadius :=
  Real.continuous_sqrt.comp bSq_continuous

theorem bSq_smul (t : ℝ) (x : P3) : bSq (t • x)=t^2*bSq x := by
  simp [bSq,Pi.smul_apply,smul_eq_mul]; ring

theorem pauliRadius_smul (t : ℝ) (ht:0≤t) (x : P3) :
    pauliRadius (t • x)=t*pauliRadius x := by
  apply (sq_eq_sq₀ (pauliRadius_nonneg _) (mul_nonneg ht (pauliRadius_nonneg x))).mp
  rw [pauliRadius_sq,bSq_smul,mul_pow,pauliRadius_sq]

theorem pauliRadius_zero_iff (x : P3) : pauliRadius x=0 ↔ x=0 := by
  constructor
  · intro h
    have hsq := pauliRadius_sq x
    rw [h,zero_pow (by decide : 2≠0)] at hsq
    unfold bSq at hsq
    have h0 : x 0=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
    have h1 : x 1=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
    have h2 : x 2=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    simp [pauliRadius,bSq]

/-- At r=0 the vector map equals zero, consistently with sinc(0)=1. -/
theorem radialMap_sinc (x : P3) : radialMap x=Real.sinc (pauliRadius x) • x := by
  by_cases h:pauliRadius x=0
  · have hx := (pauliRadius_zero_iff x).mp h
    subst x
    funext i
    simp [radialMap]
  · rw [Real.sinc_of_ne_zero h]
    rfl

theorem radialMap_continuous : Continuous radialMap := by
  have he : radialMap=(fun x : P3=>Real.sinc (pauliRadius x) • x) := funext radialMap_sinc
  rw [he]
  exact (Real.continuous_sinc.comp pauliRadius_continuous).smul continuous_id

theorem radialMap_radius (x : P3) (hx : x∈liePunctured) :
    pauliRadius (radialMap x)=Real.sin (pauliRadius x) := by
  have hp : 0<Real.sin (pauliRadius x) :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  change pauliRadius ((Real.sin (pauliRadius x)/pauliRadius x) • x)=_
  rw [pauliRadius_smul _ (div_nonneg hp.le hx.1.le),div_mul_cancel₀ _ hx.1.ne']

theorem radialMap_mem_range (x : P3) (hx : x∈liePunctured) : radialMap x∈vectorPunctured := by
  have hr := radialMap_radius x hx
  have hp : 0<Real.sin (pauliRadius x) :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  have hlt : Real.sin (pauliRadius x)<1 := by
    rw [←Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [hx.1,Real.pi_pos],hx.2.le⟩
      ⟨by linarith [Real.pi_pos],le_rfl⟩ hx.2
  refine ⟨by rw [hr]; exact hp,?_⟩
  rw [←pauliRadius_sq,hr]
  nlinarith

theorem radialMap_injOn : InjOn radialMap liePunctured := by
  intro x hx y hy he
  have hh := congrArg pauliRadius he
  rw [radialMap_radius x hx,radialMap_radius y hy] at hh
  have rEq : pauliRadius x=pauliRadius y :=
    Real.strictMonoOn_sin.injOn ⟨by linarith [hx.1,Real.pi_pos],hx.2.le⟩
      ⟨by linarith [hy.1,Real.pi_pos],hy.2.le⟩ hh
  funext i
  have hi := congrFun he i
  unfold radialMap at hi
  rw [←rEq] at hi
  exact mul_left_cancel₀ (div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx.1
    (hx.2.trans (by linarith [Real.pi_pos]))).ne' hx.1.ne') hi

theorem radialMap_image : radialMap '' liePunctured=vectorPunctured := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact radialMap_mem_range x hx
  · intro hy
    let ρ := pauliRadius y
    have hρ0 : 0<ρ := hy.1
    have hρ1 : ρ<1 := by
      have hs := pauliRadius_sq y
      change ρ^2=bSq y at hs
      nlinarith [hy.2]
    let r := Real.arcsin ρ
    have hr0 : 0<r := Real.arcsin_pos.mpr hρ0
    have hr1 : r<Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hρ1
    let x : P3 := (r/ρ) • y
    have hr : pauliRadius x=r := by
      unfold x
      rw [pauliRadius_smul _ (div_nonneg hr0.le hρ0.le)]
      change r/ρ*ρ=r
      exact div_mul_cancel₀ _ hρ0.ne'
    refine ⟨x,?_,?_⟩
    · change 0<pauliRadius x ∧ pauliRadius x<Real.pi/2
      rw [hr]
      exact ⟨hr0,hr1⟩
    · funext i
      unfold radialMap
      rw [hr,show Real.sin r=ρ from Real.sin_arcsin (by linarith) hρ1.le]
      change ρ/r*(r/ρ*y i)=y i
      field_simp [hr0.ne',hρ0.ne']

abbrev bCoordCLM (i : Fin 3) : P3→L[ℝ]ℝ := ContinuousLinearMap.proj i

def bSqDeriv (x : P3) : P3→L[ℝ]ℝ :=
  (2*x 0) • bCoordCLM 0+(2*x 1) • bCoordCLM 1+(2*x 2) • bCoordCLM 2

def radiusDeriv (x : P3) : P3→L[ℝ]ℝ :=
  (1/(2*pauliRadius x)) • bSqDeriv x

def radialScaleDeriv (x : P3) : P3→L[ℝ]ℝ :=
  ((Real.cos (pauliRadius x)*pauliRadius x-Real.sin (pauliRadius x))/(pauliRadius x)^2) • radiusDeriv x

def radialDeriv (x : P3) : P3→L[ℝ]P3 := ContinuousLinearMap.pi fun i=>
  (Real.sin (pauliRadius x)/pauliRadius x) • bCoordCLM i+x i • radialScaleDeriv x

theorem bSq_hasFDeriv (x : P3) : HasFDerivAt bSq (bSqDeriv x) x := by
  have h0 := (bCoordCLM 0).hasFDerivAt (x:=x)
  have h1 := (bCoordCLM 1).hasFDerivAt (x:=x)
  have h2 := (bCoordCLM 2).hasFDerivAt (x:=x)
  have hs := (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
  change HasFDerivAt (fun y : P3=>y 0^2+y 1^2+y 2^2) (bSqDeriv x) x
  simpa [bSqDeriv,pow_one,two_nsmul,two_mul,Pi.add_def] using hs

theorem radius_hasFDeriv (x : P3) (hx : 0<pauliRadius x) :
    HasFDerivAt pauliRadius (radiusDeriv x) x := by
  have h : bSq x≠0 := by rw [←pauliRadius_sq]; exact pow_ne_zero _ hx.ne'
  exact (bSq_hasFDeriv x).sqrt h

theorem radialScale_hasFDeriv (x : P3) (hx : 0<pauliRadius x) :
    HasFDerivAt (fun y=>Real.sin (pauliRadius y)/pauliRadius y) (radialScaleDeriv x) x := by
  have h := (Real.hasDerivAt_sin (pauliRadius x)).div (hasDerivAt_id (pauliRadius x)) hx.ne'
  have hd := h.comp_hasFDerivAt x (radius_hasFDeriv x hx)
  have he : ((Real.sin / id) ∘ pauliRadius)=(fun y=>Real.sin (pauliRadius y)/pauliRadius y) := rfl
  rw [←he]
  simpa only [radialScaleDeriv,id_eq,mul_one] using hd

theorem radialMap_hasFDeriv (x : P3) (hx : 0<pauliRadius x) :
    HasFDerivAt radialMap (radialDeriv x) x := by
  unfold radialDeriv
  apply hasFDerivAt_pi.mpr
  intro i
  simpa [radialMap,Pi.mul_def,bCoordCLM] using
    (radialScale_hasFDeriv x hx).mul ((bCoordCLM i).hasFDerivAt (x:=x))

def radialScale (x : P3) : ℝ := Real.sin (pauliRadius x)/pauliRadius x
def radialRank (x : P3) : ℝ :=
  (Real.cos (pauliRadius x)*pauliRadius x-Real.sin (pauliRadius x))/(pauliRadius x)^3

def radialJacMatrix (x : P3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j=>(if i=j then radialScale x else 0)+radialRank x*x i*x j

theorem radialDeriv_matrix (x : P3) (hx : 0<pauliRadius x) :
    LinearMap.toMatrix' (radialDeriv x).toLinearMap=radialJacMatrix x := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change ((Real.sin (pauliRadius x)/pauliRadius x) • bCoordCLM i +
      x i • radialScaleDeriv x) (Pi.single j 1)=_
  fin_cases i <;> fin_cases j <;>
    simp [radialScaleDeriv,radiusDeriv,bSqDeriv,bCoordCLM,ContinuousLinearMap.proj_apply,
      radialJacMatrix,radialScale,radialRank] <;> field_simp [hx.ne']

theorem radialJacMatrix_det (x : P3) (hx : 0<pauliRadius x) :
    Matrix.det (radialJacMatrix x)=Real.cos (pauliRadius x)*(Real.sin (pauliRadius x)/pauliRadius x)^2 := by
  have he : Matrix.det (radialJacMatrix x)=
      radialScale x^3+radialScale x^2*radialRank x*bSq x := by
    rw [Matrix.det_fin_three]
    simp [radialJacMatrix,bSq]; ring
  rw [he,←pauliRadius_sq]
  unfold radialScale radialRank
  field_simp [hx.ne']
  ring

theorem radialDeriv_det (x : P3) (hx : 0<pauliRadius x) :
    (radialDeriv x).det=Real.cos (pauliRadius x)*(Real.sin (pauliRadius x)/pauliRadius x)^2 := by
  change LinearMap.det (radialDeriv x).toLinearMap=_
  rw [←LinearMap.det_toMatrix',radialDeriv_matrix x hx,radialJacMatrix_det x hx]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.radialDeriv_det
