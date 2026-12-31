import OriginalActualCompulsoryScalarProduct851
import Mathlib.Tactic

/-! Original §11.1 likelihoods are paid ancillary factors, not free
profiles. The uniform reference alphabet price can exceed one.
Separate the zero-likelihood branch exactly; on the nonzero branch,
real logarithms of the actual positive likelihoods may be registered as
paid scalar logarithms, with no new probability normalization. -/
namespace XuGap.ActualAncillaryLikelihood851
open ActualCompulsoryScalarProduct851
open scoped BigOperators
noncomputable section
variable {D L:Type}

theorem actualZeroLikelihoodProduct (tags:Finset L)(likelihood:L→ℝ)(z:L)
    (hz:z∈tags)(hzero:likelihood z=0):
    (∏ l∈tags,(likelihood l:ℂ))=0:=by
  exact Finset.prod_eq_zero hz (by simp [hzero])

theorem actualPositiveLikelihoodProduct (tags:Finset L)(likelihood:L→ℝ)
    (hpos:∀ l∈tags,0<likelihood l):
    (∏ l∈tags,(likelihood l:ℂ))=
      ∏ l∈tags,Complex.exp ((Real.log (likelihood l):ℝ):ℂ):=by
  apply Finset.prod_congr rfl
  intro l hl
  rw [←Complex.ofReal_exp,Real.exp_log (hpos l hl)]

def joinedPaidLog (detLog:D→ℂ)(likelihood:L→ℝ):D⊕L→ℂ:=
  Sum.elim detLog (fun l=>((Real.log (likelihood l):ℝ):ℂ))

theorem actualCombinedPaidLogProduct (detRows:Finset D)(tags:Finset L)
    (detLog:D→ℂ)(likelihood:L→ℝ)(hpos:∀ l∈tags,0<likelihood l):
    (∏ d∈detRows,Complex.exp (detLog d))*(∏ l∈tags,(likelihood l:ℂ))=
      ∏ q∈detRows.disjSum tags,Complex.exp (joinedPaidLog detLog likelihood q):=by
  rw [actualPositiveLikelihoodProduct tags likelihood hpos,Finset.prod_disjSum]
  rfl

theorem actualLikelihoodBound (tags:Finset L)(likelihood:L→ℝ)(P:ℝ)
    (h0:∀ l∈tags,0≤likelihood l)(hp:∀ l∈tags,likelihood l≤Real.exp P):
    ‖∏ l∈tags,(likelihood l:ℂ)‖≤Real.exp (P*(tags.card:ℝ)):=by
  rw [Complex.norm_prod]
  calc
    _≤∏ _∈tags,Real.exp P:=by
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _) 
      intro l hl
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 l hl)] using hp l hl
    _=_:=by rw [←Real.exp_sum]; simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Both the literal paid tag product and the original frozen/determinant/
chart product stay on the same unnormalized owner. -/
theorem actualAncillaryWithLikelihood {F PType:Type}
    (frozen:Finset F)(detRows:Finset D)(profiles:Finset PType)(tags:Finset L)
    (sg:ℂ)(detLog:D→ℂ)(factor:PType→ℂ)(likelihood:L→ℝ)
    (G P H Bf Bd Bt:ℝ)(N:ℕ)
    (hG:0≤G)(hP:0≤P)(hH:0≤H)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀ d∈detRows,(detLog d).re≤P)
    (hfactor:∀ l∈profiles,‖factor l‖≤1)
    (hl0:∀ l∈tags,0≤likelihood l)(hl:∀ l∈tags,likelihood l≤Real.exp H)
    (hF:(frozen.card:ℝ)≤Bf*(N:ℝ))(hD:(detRows.card:ℝ)≤Bd*(N:ℝ))
    (hT:(tags.card:ℝ)≤Bt*(N:ℝ)):
    ‖compulsorySc frozen detRows profiles sg detLog factor*(∏ l∈tags,(likelihood l:ℂ))‖≤
      Real.exp ((G*Bf+P*Bd+H*Bt)*(N:ℝ)):=by
  rw [Complex.norm_mul]
  calc
    _≤Real.exp ((G*Bf+P*Bd)*(N:ℝ))*Real.exp (H*(tags.card:ℝ)):=
      mul_le_mul (actualCompulsoryScBound frozen detRows profiles sg detLog factor G P Bf Bd N hG hP hsg hdet hfactor hF hD)
        (actualLikelihoodBound tags likelihood H hl0 hl) (norm_nonneg _) (Real.exp_nonneg _)
    _≤_:=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh:=mul_le_mul_of_nonneg_left hT hH
      nlinarith only [hh]
end
end XuGap.ActualAncillaryLikelihood851
#print axioms XuGap.ActualAncillaryLikelihood851.actualZeroLikelihoodProduct
#print axioms XuGap.ActualAncillaryLikelihood851.actualPositiveLikelihoodProduct
#print axioms XuGap.ActualAncillaryLikelihood851.actualCombinedPaidLogProduct
#print axioms XuGap.ActualAncillaryLikelihood851.actualLikelihoodBound
#print axioms XuGap.ActualAncillaryLikelihood851.actualAncillaryWithLikelihood
