import ActualSU2SphereHaar
import Mathlib.MeasureTheory.Function.Jacobian

/-! Explicit positive-hemisphere cone in R4. The derivative and its
determinant are computed on the actual four real coordinates. The
radial variable is the cone parameter, NOT the SU2 log radius. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Matrix Real MeasureTheory Set
open scoped BigOperators ENNReal Topology Pointwise

abbrev P4 := Fin 4→ℝ
abbrev P3 := Fin 3→ℝ

def tail3 (x : P4) : P3 := fun j=>x j.succ
def bSq (b : P3) : ℝ := b 0^2+b 1^2+b 2^2
def tailSq (x : P4) : ℝ := bSq (tail3 x)
def hemiRoot (b : P3) : ℝ := Real.sqrt (1-bSq b)
def coneRoot (x : P4) : ℝ := hemiRoot (tail3 x)

def coneMap (x : P4) : P4 :=
  Fin.cons (x 0*coneRoot x) (fun j : Fin 3=>x 0*x j.succ)

abbrev coordCLM (i : Fin 4) : P4→L[ℝ]ℝ := ContinuousLinearMap.proj i

def tailSqDeriv (x : P4) : P4→L[ℝ]ℝ :=
  (2*x 1) • coordCLM 1 + (2*x 2) • coordCLM 2 + (2*x 3) • coordCLM 3

def coneRootDeriv (x : P4) : P4→L[ℝ]ℝ :=
  (1/(2*coneRoot x)) • (-tailSqDeriv x)

def coneDeriv (x : P4) : P4→L[ℝ]P4 := ContinuousLinearMap.pi
  (Fin.cons (x 0 • coneRootDeriv x+coneRoot x • coordCLM 0)
    (fun j : Fin 3=>x 0 • coordCLM j.succ+x j.succ • coordCLM 0))

theorem tailSq_hasFDeriv (x : P4) : HasFDerivAt tailSq (tailSqDeriv x) x := by
  have h1 := (coordCLM 1).hasFDerivAt (x:=x)
  have h2 := (coordCLM 2).hasFDerivAt (x:=x)
  have h3 := (coordCLM 3).hasFDerivAt (x:=x)
  have hs := (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2))
  change HasFDerivAt (fun y : P4=>y 1^2+y 2^2+y 3^2) (tailSqDeriv x) x
  simpa [tailSqDeriv,pow_one,two_nsmul,two_mul,Pi.add_def] using hs

theorem coneRoot_pos (x : P4) (h : tailSq x<1) : 0<coneRoot x :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

theorem coneRoot_sq (x : P4) (h : tailSq x<1) : (coneRoot x)^2=1-tailSq x :=
  Real.sq_sqrt (sub_nonneg.mpr h.le)

theorem coneRoot_hasFDeriv (x : P4) (h : tailSq x<1) :
    HasFDerivAt coneRoot (coneRootDeriv x) x := by
  have hd := (hasFDerivAt_const (c:=(1:ℝ)) x).sub (tailSq_hasFDeriv x)
  have hr := hd.sqrt (sub_ne_zero.mpr (ne_of_gt h))
  change HasFDerivAt (fun y : P4=>Real.sqrt (1-tailSq y)) (coneRootDeriv x) x
  simpa [coneRoot,hemiRoot,tailSq,coneRootDeriv,zero_sub] using hr

/-- The true Frechet derivative of the exact cone parametrization. -/
theorem coneMap_hasFDeriv (x : P4) (h : tailSq x<1) :
    HasFDerivAt coneMap (coneDeriv x) x := by
  unfold coneDeriv
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j=> ?_) i
  · simpa [coneMap,coordCLM,Pi.mul_def] using ((coordCLM 0).hasFDerivAt (x:=x)).mul (coneRoot_hasFDeriv x h)
  · simpa [coneMap,coordCLM,Pi.mul_def] using ((coordCLM 0).hasFDerivAt (x:=x)).mul
      ((coordCLM j.succ).hasFDerivAt (x:=x))

def coneJacMatrix (x : P4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![coneRoot x, -(x 0*x 1)/coneRoot x, -(x 0*x 2)/coneRoot x, -(x 0*x 3)/coneRoot x;
     x 1,x 0,0,0; x 2,0,x 0,0; x 3,0,0,x 0]

theorem coneDeriv_matrix (x : P4) (h : tailSq x<1) :
    LinearMap.toMatrix' (coneDeriv x).toLinearMap=coneJacMatrix x := by
  have hs := (coneRoot_pos x h).ne'
  ext i j
  refine Fin.cases ?_ (fun i=> ?_) i
  · rw [LinearMap.toMatrix'_apply]
    change (x 0 • coneRootDeriv x+coneRoot x • coordCLM 0) (Pi.single j 1) = _
    fin_cases j <;>
      simp [coneRootDeriv,tailSqDeriv,coordCLM,ContinuousLinearMap.proj_apply,
        coneJacMatrix] <;> field_simp
  · rw [LinearMap.toMatrix'_apply]
    change (x 0 • coordCLM i.succ+x i.succ • coordCLM 0) (Pi.single j 1)=_
    fin_cases i <;> fin_cases j <;>
      simp [coordCLM,ContinuousLinearMap.proj_apply,coneJacMatrix]

/-- The explicit determinant is r^3*(s+|b|^2/s), hence r^3/s. -/
theorem coneJacMatrix_det (x : P4) (h : tailSq x<1) :
    Matrix.det (coneJacMatrix x)=(x 0)^3/coneRoot x := by
  have hs := (coneRoot_pos x h).ne'
  have hs2 := coneRoot_sq x h
  have hsum : coneRoot x^2+x 1^2+x 2^2+x 3^2=1 := by
    unfold tailSq bSq tail3 at hs2
    simpa only [show (0:Fin 3).succ=1 from rfl,show (1:Fin 3).succ=2 from rfl,
      show (2:Fin 3).succ=3 from rfl] using (show coneRoot x^2+
        x (0:Fin 3).succ^2+x (1:Fin 3).succ^2+x (2:Fin 3).succ^2=1 by linarith)
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [coneJacMatrix,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  field_simp [hs]
  rw [hsum,mul_one]

theorem coneDeriv_det (x : P4) (h : tailSq x<1) :
    (coneDeriv x).det=(x 0)^3/coneRoot x := by
  change LinearMap.det (coneDeriv x).toLinearMap=_
  rw [←LinearMap.det_toMatrix',coneDeriv_matrix x h,coneJacMatrix_det x h]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.coneDeriv_det
