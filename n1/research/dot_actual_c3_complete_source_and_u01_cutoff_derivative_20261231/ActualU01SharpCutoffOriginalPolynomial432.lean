import ActualU01SharpCutoffOriginalFunctional432
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact finite-polynomial continuation and derivative of the SAME
original U01 gauge integrands. The Borel failure count partitions the
literal physical faces; no integration through a moving Borel flag,
and no dividing by the Pfaffian. Integrability and measurability
receipts are on the actual original finite regulator. -/
noncomputable section
namespace XuGap
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators

variable {n:ℕ}[NeZero n]
abbrev ActualOldSharpCountIndex432 (n:ℕ) := Fin (Fintype.card (OldPlaquetteIndex n)+1)

def actualOldSharpCount432 (η:ℝ)(U:Config n):ActualOldSharpCountIndex432 n:=
  ⟨(actualOldStartupFailed432 η U).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

def actualOldSharpCountCoeff432 (η:ℝ)(F:Config n→ℂ)
    (j:ActualOldSharpCountIndex432 n):ℂ:=
  ∫ U:Config n,if actualOldSharpCount432 η U=j then F U else 0 ∂linkMeasure n

/-- Exact finite count partition of any original supplied integrable
gauge integrand, with the actual original Haar and failed-face count.
The hPart is the measurable set of actual count equals j. -/
theorem actualOldSharpCountIntegral432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})
    (a:ActualOldSharpCountIndex432 n→ℂ):
    (∫ U:Config n,F U*a (actualOldSharpCount432 η U) ∂linkMeasure n)=
      ∑j:ActualOldSharpCountIndex432 n,a j*actualOldSharpCountCoeff432 η F j:=by
  classical
  have hInt(j:ActualOldSharpCountIndex432 n):
      Integrable (fun U:Config n=>if actualOldSharpCount432 η U=j then F U else 0)
        (linkMeasure n):=by
    have h:=hF.indicator (hPart j)
    convert h using 1
    funext U
    by_cases hp:actualOldSharpCount432 η U=j <;> simp [Set.indicator,hp]
  have hpoint(U:Config n):
      F U*a (actualOldSharpCount432 η U)=
        ∑j:ActualOldSharpCountIndex432 n,a j*
          (if actualOldSharpCount432 η U=j then F U else 0):=by
    let j0:=actualOldSharpCount432 η U
    rw [Finset.sum_eq_single j0]
    · simp [j0,mul_comm]
    · intro j _ hj
      have hne:actualOldSharpCount432 η U≠j:=Ne.symm hj
      simp [hne]
    · simp
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun j _=>(hInt j).const_mul (a j))]
  simp only [integral_const_mul,actualOldSharpCountCoeff432]

def actualOldSharpComplexIntegral432 (η:ℝ)(F:Config n→ℂ)(z:ℂ):ℂ:=
  ∫ U:Config n,F U*z^(actualOldSharpCount432 η U).val ∂linkMeasure n

theorem actualOldSharpComplexPolynomial432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})(z:ℂ):
    actualOldSharpComplexIntegral432 η F z=
      ∑j:ActualOldSharpCountIndex432 n,z^j.val*actualOldSharpCountCoeff432 η F j:=
  actualOldSharpCountIntegral432 η F hF hPart (fun j=>z^j.val)

/-- Actual complex polynomial continuation derivative, still one
original undivided gauge integrand. At real z=0 there is no divide
by z or by the configuration-dependent vacuum. -/
theorem actualOldSharpComplexIntegralDeriv432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})(z:ℂ):
    HasDerivAt (actualOldSharpComplexIntegral432 η F)
      (∫ U:Config n,F U*((actualOldSharpCount432 η U).val:ℂ)*
        z^((actualOldSharpCount432 η U).val-1) ∂linkMeasure n) z:=by
  rw [show actualOldSharpComplexIntegral432 η F = fun w=>
      ∑j:ActualOldSharpCountIndex432 n,w^j.val*actualOldSharpCountCoeff432 η F j
    from funext (actualOldSharpComplexPolynomial432 η F hF hPart)]
  have hsum:=HasDerivAt.sum (u:=Finset.univ)
    (fun j:ActualOldSharpCountIndex432 n=>fun _=>
      ((hasDerivAt_id z).pow j.val).mul_const (actualOldSharpCountCoeff432 η F j))
  have he:=actualOldSharpCountIntegral432 η F hF hPart
    (fun j=>(j.val:ℂ)*z^(j.val-1))
  have hi:(∫ U:Config n,F U*((actualOldSharpCount432 η U).val:ℂ)*
      z^((actualOldSharpCount432 η U).val-1) ∂linkMeasure n)=
      ∑j:ActualOldSharpCountIndex432 n,((j.val:ℂ)*z^(j.val-1))*
        actualOldSharpCountCoeff432 η F j:=by
    simpa [mul_assoc] using he
  rw [hi]
  simpa [mul_one,mul_assoc] using hsum

/-- Exact original U01 source integrand retained at every parameter,
not a separately chosen continuum functional. -/
def actualU01SharpComplexNumerator432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexIntegral432 η
    (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*
      fieldWord U masslessTuning q.degree (q.rows U)) z

def actualU01SharpComplexVacuum432 (r:ActualU1FiniteRegulator)
    (η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexIntegral432 η
    (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning) z

theorem actualU01SharpComplexNumeratorReal432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η z:ℝ):
    actualU01SharpComplexNumerator432 r q η (z:ℂ)=
      actualU01SharpCutoffNumerator432 r q η z:=by
  unfold actualU01SharpComplexNumerator432 actualOldSharpComplexIntegral432
    actualU01SharpCutoffNumerator432
  simp_rw [actualOldSharpWeightFailedCount432,Complex.ofReal_pow]
  rfl

theorem actualU01SharpComplexVacuumReal432 (r:ActualU1FiniteRegulator)
    (η z:ℝ):
    actualU01SharpComplexVacuum432 r η (z:ℂ)=
      actualU01SharpCutoffVacuum432 r η z:=by
  unfold actualU01SharpComplexVacuum432 actualOldSharpComplexIntegral432
    actualU01SharpCutoffVacuum432
  simp_rw [actualOldSharpWeightFailedCount432,Complex.ofReal_pow]
  rfl

end
end XuGap
#print axioms XuGap.actualOldSharpCountIntegral432
#print axioms XuGap.actualOldSharpComplexIntegralDeriv432
