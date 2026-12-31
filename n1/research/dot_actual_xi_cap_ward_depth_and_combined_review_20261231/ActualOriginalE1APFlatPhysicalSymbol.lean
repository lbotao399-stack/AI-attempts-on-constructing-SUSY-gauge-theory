import ActualOriginalE1APRadialMode
import ActualOriginalE1FlatSymbolJet
import Mathlib.Analysis.Complex.Trigonometric

/-! Actual original physical finite AP spectral symbol, then
its lifted analytic jet. No changing spin seam or using a
physical massless inverse. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.OriginalMeasure XuGap.ActualU2GaugeMass XuGap.ActualU1AdmittedPolarityU01
open scoped BigOperators Matrix Matrix.L2OpNorm
variable {n:ℕ}[NeZero n]

def actualOldPhase (q:Fin 4→ℝ)(t:ℝ)(μ:Fin 4):ℂ :=
  Complex.exp (((t*q μ:ℝ):ℂ)*Complex.I)

theorem actualOldPhaseEvenOdd (x:ℝ):
    (Complex.exp ((x:ℂ)*Complex.I)+
      (Complex.exp ((x:ℂ)*Complex.I))⁻¹)/2=(Real.cos x:ℂ) ∧
    (Complex.exp ((x:ℂ)*Complex.I)-
      (Complex.exp ((x:ℂ)*Complex.I))⁻¹)/2=(Real.sin x:ℂ)*Complex.I := by
  rw [←Complex.exp_neg,show -((x:ℂ)*Complex.I)=(((-x:ℝ):ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  constructor <;> ring

/-- The native same spin/color fiber coefficient equals the
actual Wilson analytic sin/cos symbol on every AP sample. -/
theorem actualOldPhaseWilsonFiber (q:Fin 4→ℝ)(t:ℝ):
    actualOldAPWilsonFiber (actualOldPhase q t)=
      fiberSpin (actualOldFlatWilsonSymbol q t) := by
  ext a b
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,d⟩
  unfold actualOldAPWilsonFiber actualOldFlatWilsonSymbol actualOldFlatEven actualOldPhase
  simp only [Fin.sum_univ_four]
  have h0:=actualOldPhaseEvenOdd (t*q 0)
  have h1:=actualOldPhaseEvenOdd (t*q 1)
  have h2:=actualOldPhaseEvenOdd (t*q 2)
  have h3:=actualOldPhaseEvenOdd (t*q 3)
  by_cases h:c=d <;> by_cases hij:i=j <;>
    simp [fiberSpin,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h,hij,
      h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,
      div_eq_mul_inv,mul_comm] <;> ring

/-- Literal four gamma matrices and grading give scalar H²
for the free Wilson symbol. This is a finite matrix identity
at all real lifted momenta, not just small AP p. -/
theorem actualOldHermWilsonSymbolSquare (q:Fin 4→ℝ)(t:ℝ):
    (gradingSpin*actualOldFlatWilsonSymbol q t)^2=
      (actualOldFlatRadiusSq q t:ℂ) • (1:OldSpinMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two,actualOldFlatWilsonSymbol,actualOldFlatRadiusSq,
      actualOldFlatEven,actualOldFlatSinSq,gradingSpin,gammaSpin,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.one_apply,Complex.I_mul_I] <;> ring

theorem actualOldFiberSpinScale (M:OldSpinMat)(c:ℂ):
    fiberSpin (c • M)=c • fiberSpin M:=by
  ext i j
  simp [fiberSpin,Matrix.kronecker,Matrix.kroneckerMap,mul_assoc]

theorem actualOldAPModeH (hn:1<n)(q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)
    (v:OldFiber→ℂ):
    wilsonH (1:Config n)*ᵥactualOldAPMode q v=
      actualOldAPMode q ((fiberSpin gradingSpin*actualOldAPWilsonFiber q)*ᵥv):=by
  rw [wilsonH,←Matrix.mulVec_mulVec,actualOldAPWilsonMode hn q hq]
  unfold chir
  rw [actualOldAPModeLiftSpin,Matrix.mulVec_mulVec]

theorem actualOldAPModeHsquare (hn:1<n)(q:Fin 4→ℝ)(t:ℝ)
    (hq:∀μ,actualOldPhase q t μ^n= -1)(v:OldFiber→ℂ):
    (wilsonH (1:Config n))^2*ᵥactualOldAPMode (actualOldPhase q t) v=
      ((actualOldFlatRadiusSq q t:ℝ):ℂ) • actualOldAPMode (actualOldPhase q t) v:=by
  rw [pow_two,←Matrix.mulVec_mulVec,actualOldAPModeH hn _ hq,
    actualOldAPModeH hn _ hq,Matrix.mulVec_mulVec,actualOldPhaseWilsonFiber,
    ←fiberSpin_mul,←fiberSpin_mul,←pow_two,actualOldHermWilsonSymbolSquare,
    actualOldFiberSpinScale,fiberSpin_one,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  change actualOldAPModeLinear (n:=n) (actualOldPhase q t)
    (((actualOldFlatRadiusSq q t:ℝ):ℂ) • v)=_
  exact map_smul _ _ _

/-- Physical old AP overlap, with its exact radial denominator
from the native admitted binomial sign. Actual hgap is supplied
by the identity gauge's native true admitted support. -/
theorem actualOldAPTwiceOverlapMode (hn:1<n)(q:Fin 4→ℝ)(t:ℝ)
    (hq:∀μ,actualOldPhase q t μ^n= -1)(v:OldFiber→ℂ)
    (hs:0<actualOldFlatRadiusSq q t)(hupper:actualOldFlatRadiusSq q t≤256)
    (hgap:‖slack (wilsonH (1:Config n))‖≤1023/1024):
    ((2:ℂ) • overlap (1:Config n))*ᵥactualOldAPMode (actualOldPhase q t) v=
      actualOldAPMode (actualOldPhase q t)
        (fiberSpin (actualOldFlatTwiceOverlapSymbol q t)*ᵥv):=by
  have he:((2:ℂ) • overlap (1:Config n))=
      1+chir*polarity (wilsonH (1:Config n)):=by
    unfold overlap
    rw [smul_smul]
    norm_num
  rw [he,polar_left,Matrix.add_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,
    actualOldAPRadialMode _ v _ hs hupper (actualOldAPModeHsquare hn q t hq v) hgap]
  let L:=actualOldAPModeLinear (n:=n) (actualOldPhase q t)
  change L v+wilsonX (1:Config n)*ᵥ
      (((Real.sqrt (actualOldFlatRadiusSq q t))⁻¹:ℂ) • L v)=_
  rw [Matrix.mulVec_smul,actualOldAPWilsonMode hn _ hq,actualOldPhaseWilsonFiber]
  -- The original fiberSpin is complex-linear in its spin matrix:
  -- expand directly to retain the same color identity factor.
  unfold actualOldFlatTwiceOverlapSymbol
  ext i
  simp [L,actualOldAPModeLinear,actualOldAPMode,fiberSpin,Matrix.kronecker,
    Matrix.kroneckerMap,Matrix.mulVec,dotProduct,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul,Matrix.one_apply] <;> ring

theorem actualOldFlatRadiusBounds (q:Fin 4→ℝ)(t:ℝ):
    0<actualOldFlatRadiusSq q t ∧ actualOldFlatRadiusSq q t≤256 := by
  let a:=fun μ:Fin 4=>1-Real.cos (t*q μ)
  have ha:∀μ,0≤a μ ∧ a μ≤2:=by
    intro μ
    dsimp [a]
    constructor <;> linarith [Real.cos_le_one (t*q μ),Real.neg_one_le_cos (t*q μ)]
  have he:actualOldFlatRadiusSq q t=1+2*(a 0*a 1+a 0*a 2+a 0*a 3+
      a 1*a 2+a 1*a 3+a 2*a 3):=by
    dsimp [actualOldFlatRadiusSq,actualOldFlatEven,actualOldFlatSinSq,a]
    simp only [Fin.sum_univ_four]
    nlinarith [Real.sin_sq_add_cos_sq (t*q 0),Real.sin_sq_add_cos_sq (t*q 1),
      Real.sin_sq_add_cos_sq (t*q 2),Real.sin_sq_add_cos_sq (t*q 3)]
  have hp:∀i j:Fin 4,0≤a i*a j ∧ a i*a j≤4:=by
    intro i j
    exact ⟨mul_nonneg (ha i).1 (ha j).1,
      calc a i*a j≤2*a j:=mul_le_mul_of_nonneg_right (ha i).2 (ha j).1
        _≤4:=by linarith [(ha j).2]⟩
  rw [he]
  constructor <;> linarith [(hp 0 1).1,(hp 0 2).1,(hp 0 3).1,
    (hp 1 2).1,(hp 1 3).1,(hp 2 3).1,(hp 0 1).2,(hp 0 2).2,(hp 0 3).2,
    (hp 1 2).2,(hp 1 3).2,(hp 2 3).2]

/-- No free collar or physical gap assumption remains for the
actual identity field; its native density is strictly positive. -/
theorem actualOldAPTwiceOverlapPhysical (hn:1<n)(q:Fin 4→ℝ)(t:ℝ)
    (hq:∀μ,actualOldPhase q t μ^n= -1)(v:OldFiber→ℂ):
    ((2:ℂ) • overlap (1:Config n))*ᵥactualOldAPMode (actualOldPhase q t) v=
      actualOldAPMode (actualOldPhase q t)
        (fiberSpin (actualOldFlatTwiceOverlapSymbol q t)*ᵥv):=by
  have hpos:0<gaugeDensity 0 (1:Config n):=identity_gauge_positive (n:=n) 0
  exact actualOldAPTwiceOverlapMode hn q t hq v (actualOldFlatRadiusBounds q t).1
    (actualOldFlatRadiusBounds q t).2 (actual_slack_admitted 0 1 (ne_of_gt hpos))

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldAPTwiceOverlapMode
