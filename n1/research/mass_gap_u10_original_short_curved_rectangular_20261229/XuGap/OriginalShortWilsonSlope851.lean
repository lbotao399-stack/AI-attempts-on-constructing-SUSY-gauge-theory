import XuGap.OriginalShortPoleSlope851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable (M:ℝ)(hM:M≠0)(p:Fin 4→ℝ)
def originalShortWilsonArg851 (j:Fin 4)(t:ℝ):ℝ:=t*p j/M
def originalShortWilsonK851 (t:ℝ):ℝ:= (∑ j:Fin 4,(1-Real.cos (originalShortWilsonArg851 M p j t)))-1
def originalShortWilsonS851 (t:ℝ):ℝ:=∑ j:Fin 4,(Real.sin (originalShortWilsonArg851 M p j t))^2
def originalShortWilsonW851 (t:ℝ):ℝ:=Real.sqrt ((originalShortWilsonK851 M p t)^2+originalShortWilsonS851 M p t)
def originalShortWilsonD851 (t:ℝ):ℝ:=M^2*(originalShortWilsonW851 M p t+originalShortWilsonK851 M p t)
def originalShortWilsonDvec851 (j:Fin 4)(t:ℝ):ℝ:=M*Real.sin (originalShortWilsonArg851 M p j t)
@[simp] theorem originalShortWilsonArg_zero851 (j:Fin 4):originalShortWilsonArg851 M p j 0=0:=by simp [originalShortWilsonArg851]
@[simp] theorem originalShortWilsonK_zero851:originalShortWilsonK851 M p 0= -1:=by simp [originalShortWilsonK851]
@[simp] theorem originalShortWilsonS_zero851:originalShortWilsonS851 M p 0=0:=by simp [originalShortWilsonS851]
@[simp] theorem originalShortWilsonW_zero851:originalShortWilsonW851 M p 0=1:=by simp [originalShortWilsonW851]
@[simp] theorem originalShortWilsonD_zero851:originalShortWilsonD851 M p 0=0:=by simp [originalShortWilsonD851]
@[simp] theorem originalShortWilsonDvec_zero851 (j:Fin 4):originalShortWilsonDvec851 M p j 0=0:=by simp [originalShortWilsonDvec851]
theorem originalShortWilsonArg_deriv851 (j:Fin 4):HasDerivAt (originalShortWilsonArg851 M p j) (p j/M) 0:=by
  simpa [originalShortWilsonArg851] using (((hasDerivAt_id (0:ℝ)).mul_const (p j)).div_const M)
theorem originalShortWilsonCos_deriv851 (j:Fin 4):
    HasDerivAt (fun t=>Real.cos (originalShortWilsonArg851 M p j t)) 0 0:=by
  simpa using (Real.hasDerivAt_cos (originalShortWilsonArg851 M p j 0)).comp 0 (originalShortWilsonArg_deriv851 M p j)
theorem originalShortWilsonSin_deriv851 (j:Fin 4):
    HasDerivAt (fun t=>Real.sin (originalShortWilsonArg851 M p j t)) (p j/M) 0:=by
  simpa using (Real.hasDerivAt_sin (originalShortWilsonArg851 M p j 0)).comp 0 (originalShortWilsonArg_deriv851 M p j)
theorem originalShortWilsonK_deriv851:HasDerivAt (originalShortWilsonK851 M p) 0 0:=by
  have h:(HasDerivAt (fun t:ℝ=>∑ j:Fin 4,(1-Real.cos (originalShortWilsonArg851 M p j t))) (∑ _:Fin 4,(0:ℝ)) 0):=
    HasDerivAt.sum (fun j _=>by simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (originalShortWilsonCos_deriv851 M p j))
  change HasDerivAt (fun t:ℝ=>(∑ j:Fin 4,(1-Real.cos (originalShortWilsonArg851 M p j t)))-1) 0 0
  simpa only [Finset.sum_const_zero] using h.sub_const 1
theorem originalShortWilsonS_deriv851:HasDerivAt (originalShortWilsonS851 M p) 0 0:=by
  have h:(HasDerivAt (fun t:ℝ=>∑ j:Fin 4,(Real.sin (originalShortWilsonArg851 M p j t))^2) (∑ _:Fin 4,(0:ℝ)) 0):=
    HasDerivAt.sum (fun j _=>by simpa using (originalShortWilsonSin_deriv851 M p j).pow 2)
  simpa [originalShortWilsonS851] using h
theorem originalShortWilsonW_deriv851:HasDerivAt (originalShortWilsonW851 M p) 0 0:=by
  have hh:HasDerivAt (fun t=> (originalShortWilsonK851 M p t)^2+originalShortWilsonS851 M p t) 0 0:=by
    simpa using HasDerivAt.add ((originalShortWilsonK_deriv851 M p).pow 2) (originalShortWilsonS_deriv851 M p)
  have h0:originalShortWilsonK851 M p 0 ^ 2+originalShortWilsonS851 M p 0≠0:=by simp
  simpa [originalShortWilsonW851] using (Real.hasDerivAt_sqrt h0).comp 0 hh
/-- Actual Wilson principal D=M²(ω+k) is zero with zero derivative;
not an independent hypothesized pole-numerator normalization. -/
theorem originalShortWilsonD_deriv851:HasDerivAt (originalShortWilsonD851 M p) 0 0:=by
  simpa [originalShortWilsonD851] using (HasDerivAt.add (originalShortWilsonW_deriv851 M p) (originalShortWilsonK_deriv851 M p)).const_mul (M^2)
include hM in
/-- The actual principal d=M sin(p/M) has derivative exactly the
original axis, independent of deeper smoothing history. -/
theorem originalShortWilsonDvec_deriv851 (j:Fin 4):HasDerivAt (originalShortWilsonDvec851 M p j) (p j) 0:=by
  have h:= (originalShortWilsonSin_deriv851 M p j).const_mul M
  simpa [originalShortWilsonDvec851,mul_div_cancel₀, mul_comm, hM] using h
#print axioms originalShortWilsonD_deriv851
#print axioms originalShortWilsonDvec_deriv851
end
end XuGap.NativeSchwartz
