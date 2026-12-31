import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The literal old unit-link Wilson symbol, and first radial
moment of the actual overlap sign formula. Binding to the full
finite all-AP operator is the true signed shift Fourier reindex,
not an arbitrary symbol approximation. The local derivative
below is on the lifted cover, not a periodic affine test. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
abbrev OldSpinMat := Matrix (Fin 4) (Fin 4) ℂ

def actualOldFlatEven (q:Fin 4→ℝ)(t:ℝ):ℝ:=
  -1+∑ μ:Fin 4,(1-Real.cos (t*q μ))
def actualOldFlatSinSq (q:Fin 4→ℝ)(t:ℝ):ℝ:=
  ∑ μ:Fin 4,(Real.sin (t*q μ))^2
def actualOldFlatRadiusSq (q:Fin 4→ℝ)(t:ℝ):ℝ:=
  (actualOldFlatEven q t)^2+actualOldFlatSinSq q t
def actualOldFlatWilsonSymbol (q:Fin 4→ℝ)(t:ℝ):OldSpinMat:=
  actualOldFlatEven q t • (1:OldSpinMat)+
    ∑ μ:Fin 4,Real.sin (t*q μ) • (Complex.I • gammaSpin μ)
def actualOldFlatTwiceOverlapSymbol (q:Fin 4→ℝ)(t:ℝ):OldSpinMat:=
  1+(Real.sqrt (actualOldFlatRadiusSq q t))⁻¹ • actualOldFlatWilsonSymbol q t

theorem actualOldFlatSinDerivative (q:ℝ):
    HasDerivAt (fun t:ℝ=>Real.sin (t*q)) q 0:=by
  have h:HasDerivAt (fun t:ℝ=>t*q) q 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const q
  have hsin:HasDerivAt Real.sin 1 ((0:ℝ)*q):=by
    simpa using Real.hasDerivAt_sin ((0:ℝ)*q)
  simpa [Function.comp_def] using hsin.comp 0 h

theorem actualOldFlatCosDerivative (q:ℝ):
    HasDerivAt (fun t:ℝ=>Real.cos (t*q)) 0 0:=by
  have h:HasDerivAt (fun t:ℝ=>t*q) q 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const q
  have hcos:HasDerivAt Real.cos 0 ((0:ℝ)*q):=by
    simpa using Real.hasDerivAt_cos ((0:ℝ)*q)
  simpa [Function.comp_def] using hcos.comp 0 h

theorem actualOldFlatEvenDerivative (q:Fin 4→ℝ):
    HasDerivAt (actualOldFlatEven q) 0 0:=by
  let h:=fun μ:Fin 4=>(actualOldFlatCosDerivative (q μ)).const_sub (1:ℝ)
  simpa [actualOldFlatEven,Fin.sum_univ_four] using
    ((((h 0).add (h 1)).add (h 2)).add (h 3)).const_add (-1:ℝ)

theorem actualOldFlatRadiusDerivative (q:Fin 4→ℝ):
    HasDerivAt (actualOldFlatRadiusSq q) 0 0:=by
  let h:=fun μ:Fin 4=>(actualOldFlatSinDerivative (q μ)).pow 2
  simpa [actualOldFlatRadiusSq,actualOldFlatEven,actualOldFlatSinSq,Fin.sum_univ_four] using
    ((actualOldFlatEvenDerivative q).pow 2).add
      ((((h 0).add (h 1)).add (h 2)).add (h 3))

theorem actualOldFlatRadiusZero (q:Fin 4→ℝ):
    actualOldFlatRadiusSq q 0=1:=by
  simp [actualOldFlatRadiusSq,actualOldFlatEven,actualOldFlatSinSq]

theorem actualOldFlatInverseRadiusDerivative (q:Fin 4→ℝ):
    HasDerivAt (fun t=> (Real.sqrt (actualOldFlatRadiusSq q t))⁻¹) 0 0:=by
  have hs:HasDerivAt Real.sqrt (1/2) (actualOldFlatRadiusSq q 0):=by
    rw [actualOldFlatRadiusZero]
    simpa using Real.hasDerivAt_sqrt (x:=1) one_ne_zero
  have h:=hs.comp 0 (actualOldFlatRadiusDerivative q)
  have h':HasDerivAt (fun t=>Real.sqrt (actualOldFlatRadiusSq q t)) 0 0:=by
    simpa [Function.comp_def] using h
  simpa [actualOldFlatRadiusZero] using h'.inv (by simp [actualOldFlatRadiusZero])

theorem actualOldFlatWilsonDerivative (q:Fin 4→ℝ):
    HasDerivAt (actualOldFlatWilsonSymbol q)
      (∑ μ:Fin 4,q μ • (Complex.I • gammaSpin μ)) 0:=by
  let h:=fun μ:Fin 4=>(actualOldFlatSinDerivative (q μ)).smul_const
    (Complex.I • gammaSpin μ)
  simpa [actualOldFlatWilsonSymbol,Fin.sum_univ_four] using
    ((actualOldFlatEvenDerivative q).smul_const (1:OldSpinMat)).add
      ((((h 0).add (h 1)).add (h 2)).add (h 3))

theorem actualOldFlatTwiceOverlapDerivative (q:Fin 4→ℝ):
    HasDerivAt (actualOldFlatTwiceOverlapSymbol q)
      (∑ μ:Fin 4,q μ • (Complex.I • gammaSpin μ)) 0:=by
  have h:=(actualOldFlatInverseRadiusDerivative q).smul
    (actualOldFlatWilsonDerivative q)
  simpa [actualOldFlatTwiceOverlapSymbol,actualOldFlatRadiusZero] using
    h.const_add (1:OldSpinMat)

theorem actualOldFlatTwiceOverlapZero (q:Fin 4→ℝ):
    actualOldFlatTwiceOverlapSymbol q 0=0:=by
  simp [actualOldFlatTwiceOverlapSymbol,actualOldFlatRadiusZero,
    actualOldFlatWilsonSymbol,actualOldFlatEven]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldFlatTwiceOverlapDerivative
