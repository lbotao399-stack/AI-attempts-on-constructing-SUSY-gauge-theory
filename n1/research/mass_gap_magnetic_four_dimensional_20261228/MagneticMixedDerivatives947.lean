import Mathlib

namespace XuGap.MagneticMixedDerivatives947
noncomputable section
open scoped BigOperators

abbrev MagCoord := Fin 4→ℝ
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E]

def e (i:Fin 4) : MagCoord := Pi.single i 1

def pD (i:Fin 4) (f:MagCoord→E) (x:MagCoord) : E :=
  fderiv ℝ f x (e i)

def cov (c:Fin 4→MagCoord→ℂ) (i:Fin 4) (f:MagCoord→E) (x:MagCoord) : E :=
  pD i f x+c i x • f x

/-- Actual affine reference connection in two independent coordinate
planes. MagCoordinates are 0,1 then 2,3. The curvature occurs only within
each plane. -/
def magneticC (m n:ℕ) : Fin 4→MagCoord→ℂ :=
  ![fun _=>0,
    fun x=>-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x 0:ℂ)),
    fun _=>0,
    fun x=>-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x 2:ℂ))]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E] in
theorem partial_contDiff (i:Fin 4) (f:MagCoord→E)
    (hf:ContDiff ℝ 2 f) : ContDiff ℝ 1 (pD i f) := by
  exact hf.contDiff_fderiv_apply (by norm_num) |>.comp
    (contDiff_id.prodMk contDiff_const)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E] in
/-- The two coordinate directional derivatives commute for every actual
C² section of the magnetic cover, by symmetry of the second Fréchet
derivative. -/
theorem partial_commute (i j:Fin 4) (f:MagCoord→E) (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    pD i (pD j f) x=pD j (pD i f) x := by
  have he : fderiv ℝ (pD j f) x =
      ((ContinuousLinearMap.apply ℝ E (e j)).comp (fderiv ℝ (fderiv ℝ f) x)) := by
    unfold pD
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num) x
    exact (((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
  have he' : fderiv ℝ (pD i f) x =
      ((ContinuousLinearMap.apply ℝ E (e i)).comp (fderiv ℝ (fderiv ℝ f) x)) := by
    unfold pD
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num) x
    exact (((ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
  unfold pD at *
  rw [he,he']
  change fderiv ℝ (fderiv ℝ f) x (e i) (e j)=fderiv ℝ (fderiv ℝ f) x (e j) (e i)
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)) (e i) (e j)


def magneticCLM (m n:ℕ) : Fin 4→MagCoord→L[ℝ]ℂ :=
  ![0, (-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ))) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (0:Fin 4))),
    0, (-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ))) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (2:Fin 4)))]

theorem magneticCLM_eq (m n:ℕ) (i:Fin 4) (x:MagCoord) :
    magneticCLM m n i x=magneticC m n i x := by
  fin_cases i <;> simp [magneticCLM,magneticC]

theorem magneticC_contDiff (m n:ℕ) (i:Fin 4) :
    ContDiff ℝ 2 (magneticC m n i) := by
  have h : magneticC m n i=magneticCLM m n i := funext (fun x=>(magneticCLM_eq m n i x).symm)
  rw [h]
  exact (magneticCLM m n i).contDiff

/-- The two planes are distinct iff exactly one direction lies in 0,1. -/
def crossPlane (i j:Fin 4) : Prop :=
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)

/-- Actual affine connection has no cross-plane derivatives. -/
theorem magneticC_cross_deriv (m n:ℕ) (i j:Fin 4) (h:crossPlane i j) (x:MagCoord) :
    pD i (magneticC m n j) x=0 := by
  have he : magneticC m n j=magneticCLM m n j := funext (fun x=>(magneticCLM_eq m n j x).symm)
  rw [he]
  unfold pD
  rw [(magneticCLM m n j).fderiv]
  fin_cases i <;> fin_cases j <;> simp [crossPlane] at h <;>
    simp [magneticCLM,e,Pi.single_eq_of_ne]

omit [SMulCommClass ℝ ℂ E] in
theorem cov_partial_expansion (c:Fin 4→MagCoord→ℂ) (i j:Fin 4)
    (f:MagCoord→E) (hf:ContDiff ℝ 2 f) (hc:∀ j, ContDiff ℝ 2 (c j)) (x:MagCoord) :
    pD i (cov c j f) x = pD i (pD j f) x+
      pD i (c j) x • f x+c j x • pD i f x := by
  have df := hf.differentiable (by norm_num) x
  have dc := (hc j).differentiable (by norm_num) x
  have dp := (partial_contDiff j f hf).differentiable (by norm_num) x
  change (fderiv ℝ (fun y=>pD j f y+c j y • f y) x) (e i) = _
  rw [fderiv_add dp (dc.smul df),fderiv_smul dc df]
  simp only [pD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply]
  abel

omit [SMulCommClass ℝ ℂ E] in
/-- Exact covariant derivative commutation across the two actual magnetic
planes. C² section regularity is the only differential hypothesis. -/
theorem magnetic_cross_cov_commute (m n:ℕ) (i j:Fin 4) (h:crossPlane i j)
    (f:MagCoord→E) (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    cov (magneticC m n) i (cov (magneticC m n) j f) x =
      cov (magneticC m n) j (cov (magneticC m n) i f) x := by
  have h' : crossPlane j i := h.elim Or.inr Or.inl
  change pD i (cov (magneticC m n) j f) x+magneticC m n i x • cov (magneticC m n) j f x =
    pD j (cov (magneticC m n) i f) x+magneticC m n j x • cov (magneticC m n) i f x
  rw [cov_partial_expansion _ _ _ f hf (magneticC_contDiff m n),
    cov_partial_expansion _ _ _ f hf (magneticC_contDiff m n),
    magneticC_cross_deriv m n i j h,magneticC_cross_deriv m n j i h',
    partial_commute i j f hf]
  unfold cov
  simp only [smul_add,smul_smul]
  rw [mul_comm (magneticC m n i x) (magneticC m n j x)]
  abel


end
end XuGap.MagneticMixedDerivatives947
#print axioms XuGap.MagneticMixedDerivatives947.partial_contDiff
#print axioms XuGap.MagneticMixedDerivatives947.partial_commute

#print axioms XuGap.MagneticMixedDerivatives947.magneticCLM_eq
#print axioms XuGap.MagneticMixedDerivatives947.magneticC_contDiff
#print axioms XuGap.MagneticMixedDerivatives947.magneticC_cross_deriv
#print axioms XuGap.MagneticMixedDerivatives947.cov_partial_expansion
#print axioms XuGap.MagneticMixedDerivatives947.magnetic_cross_cov_commute
