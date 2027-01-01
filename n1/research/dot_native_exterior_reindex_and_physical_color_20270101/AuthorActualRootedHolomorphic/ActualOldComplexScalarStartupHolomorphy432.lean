import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic
noncomputable section
open scoped ComplexConjugate Topology
namespace ActualOldComplexScalarStartupHolomorphy
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- The two real coefficient arrays assemble to the actual holomorphic
scalar z·v, not to a real-part-dependent interaction. -/
theorem plus (v:E)(z:ℂ):
    (z.re:ℂ) • v + Complex.I • ((z.im:ℂ) • v)=z • v :=by
  rw [smul_smul,←add_smul]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
theorem minus_conj (v:E)(z:ℂ):
    ((starRingEnd ℂ z).re:ℂ) • v - Complex.I • (((starRingEnd ℂ z).im:ℂ) • v)=z • v:=by
  rw [smul_smul,←sub_smul]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
/-- Holomorphic in the upper coefficient and in the conjugate-reflected
lower coefficient exactly as the native Pair.plus/Pair.minus conventions. -/
theorem holo (v:E)(S:Set ℂ)(f:ℂ→ℂ)(h:IsOpen S)(hf:DifferentiableOn ℂ f S):
   DifferentiableOn ℂ (fun z=>(f z).re • v + Complex.I • ((f z).im • v)) S ∧
   DifferentiableOn ℂ
    (fun z=>(f (starRingEnd ℂ z)).re • v - Complex.I • ((f (starRingEnd ℂ z)).im • v))
    ((starRingEnd ℂ) ⁻¹' S) :=by
  constructor
  · have h1 : DifferentiableOn ℂ (fun z=>f z • v) S := hf.smul (differentiableOn_const _)
    apply h1.congr
    intro z _
    rw [←Complex.coe_smul,←Complex.coe_smul,plus]
  · have hg : DifferentiableOn ℂ (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' S) :=
      fun z hz=>(differentiableAt_conj_conj_iff.mpr ((hf _ hz).differentiableAt (h.mem_nhds hz))).differentiableWithinAt
    apply (hg.smul (differentiableOn_const v)).congr
    intro z _
    rw [←Complex.coe_smul,←Complex.coe_smul]
    have e := minus_conj v (starRingEnd ℂ (f (starRingEnd ℂ z)))
    simpa using e
end ActualOldComplexScalarStartupHolomorphy
#print axioms ActualOldComplexScalarStartupHolomorphy.plus
#print axioms ActualOldComplexScalarStartupHolomorphy.minus_conj
#print axioms ActualOldComplexScalarStartupHolomorphy.holo
