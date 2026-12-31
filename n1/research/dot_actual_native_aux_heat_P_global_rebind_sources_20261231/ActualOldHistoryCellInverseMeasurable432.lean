import ActualOldHistoryCorrectorContourBorel432
import ActualSelectedWindowPrimitiveMeasurable432

/-! Exact same native current cell Gram contour inverse
entry Borel by finite determinant/adjugate, with actual
ζ parameter and actual real momentum cube. hGram is the
original fixed-history analytic strip (entrywise continuous)
on the real box, not an independent fitted matrix. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory Set Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type}[MeasurableSpace Z]

theorem actualOldComplexDetMeasurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℂ)(hF:∀i j,Measurable (fun z=>F z i j)):
    Measurable (fun z=>(F z).det):=by
  simp_rw [Matrix.det_apply]
  apply Finset.measurable_sum
  intro σ _
  exact measurable_const.smul (Finset.measurable_prod _ (fun i _=>hF (σ i) i))

theorem actualOldComplexAdjugateMeasurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℂ)(hF:∀i j,Measurable (fun z=>F z i j))(i j:K):
    Measurable (fun z=>(F z).adjugate i j):=by
  simp_rw [Matrix.adjugate_apply,Matrix.cramer_apply]
  apply actualOldComplexDetMeasurable432
  intro a b
  by_cases hb:b=i
  · simp [Matrix.updateCol,hb];exact measurable_const
  · simpa [Matrix.updateCol,hb] using hF a b

theorem actualOldComplexInverseEntryMeasurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℂ)(hF:∀i j,Measurable (fun z=>F z i j))(i j:K):
    Measurable (fun z=>(F z)⁻¹ i j):=by
  simp_rw [Matrix.nonsing_inv_apply,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (actualOldComplexDetMeasurable432 F hF).inv.mul
    (actualOldComplexAdjugateMeasurable432 F hF i j)

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (ζ:Z→ℂ)(hζ:Measurable ζ)
variable (hGram:∀i j:ActualCellCompression s.L,Measurable (fun p:Fin 4→ℝ=>
  if p∈physicalMomentumBox then actualOldHistoryCellGram432 hs s (fun μ=>(p μ:ℂ)) i j else 0))

include hζ hGram in
theorem actualOldHistoryCellContourKernelMeasurable432(i j:ActualCellCompression s.L):
    Measurable (fun p:Z×(Fin 4→ℝ)=>if p.2∈physicalMomentumBox then
      actualOldHistoryCellResolvent432 hs s (ζ p.1) (fun μ=>(p.2 μ:ℂ)) i j else 0):=by
  classical
  have hb:MeasurableSet physicalMomentumBox:=by
    have he:physicalMomentumBox=⋂ μ:Fin 4,{p:Fin 4→ℝ|p μ∈Set.Icc (-Real.pi) Real.pi}:=by
      ext p;simp [physicalMomentumBox]
    rw [he]
    exact MeasurableSet.iInter (fun μ=>measurableSet_Icc.preimage (measurable_pi_apply μ))
  let G:=fun p:Z×(Fin 4→ℝ)=>fun i j:ActualCellCompression s.L=>
    (if p.2∈physicalMomentumBox then actualOldHistoryCellGram432 hs s (fun μ=>(p.2 μ:ℂ)) i j else 0)-
      (ζ p.1)*(1:Matrix (ActualCellCompression s.L) (ActualCellCompression s.L) ℂ) i j
  have hG:∀i j,Measurable (fun p=>G p i j):=fun i j=>
    ((hGram i j).comp measurable_snd).sub ((hζ.comp measurable_fst).mul measurable_const)
  have he:(fun p:Z×(Fin 4→ℝ)=>if p.2∈physicalMomentumBox then
      actualOldHistoryCellResolvent432 hs s (ζ p.1) (fun μ=>(p.2 μ:ℂ)) i j else 0)=
      (fun p=>if p.2∈physicalMomentumBox then (G p)⁻¹ i j else 0):=by
    funext p
    by_cases hp:p.2∈physicalMomentumBox
    · simp only [hp,if_true]
      congr 2
      ext a b
      simp [G,hp,actualOldHistoryCellResolvent432,Matrix.smul_apply,smul_eq_mul]
    · simp [hp]
  rw [he]
  exact Measurable.ite (hb.preimage measurable_snd) (actualOldComplexInverseEntryMeasurable432 G hG i j)
    measurable_const

end
end Step17Source.Occupied.Marked
