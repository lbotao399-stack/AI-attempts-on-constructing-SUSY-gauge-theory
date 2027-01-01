import ActualOldThreeFormRange432
import ActualOldExteriorHarmonicSlope432

/-! Every actual complex three-form is the limit of images of the
actual d2 on a real punctured momentum line. All signed face slots
are preserved, and no complex-momentum spectral assertion is used. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Filter Set
open scoped BigOperators Matrix Topology

theorem actualOldExteriorWedgeScalar432 (r:ℕ)(n:Fin 4→ℂ)(a:ℂ):
    actualOldExteriorLinearWedge432 r (fun i=>a*n i)=
      a • actualOldExteriorLinearWedge432 r n:=by
  ext I J
  simp only [actualOldExteriorLinearWedge432,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:I.val.erase i=J.val <;> simp [h,mul_comm,mul_left_comm,mul_assoc]

theorem actualOldExteriorSlopeVector432 (r:ℕ)(n:Fin 4→ℝ)(u:HistFace r→ℂ):
    Tendsto (fun t:ℝ=>(t:ℂ)⁻¹ • (histDnext r (actualOldRealMomentumLine432 n t)).mulVec u)
      (𝓝[≠] (0:ℝ))
      (𝓝 ((actualOldExteriorLinearWedge432 r (fun i=>Complex.I*(n i:ℂ))).mulVec u)):=by
  apply tendsto_pi_nhds.mpr
  intro I
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply tendsto_finsetSum
  intro J _
  convert (actualOldExteriorRealSlopeEntry432 r n I J).mul tendsto_const_nhds using 1
  funext t
  ring

theorem actualOldThreeFormHarmonicApproximation432 (z:HistFace 3→ℂ):
    ∃n:Fin 4→ℝ,n≠0∧∃u:HistFace 2→ℂ,
      Tendsto (fun t:ℝ=>(histDnext 2 (actualOldRealMomentumLine432 n t)).mulVec ((t:ℂ)⁻¹ • u))
        (𝓝[≠] (0:ℝ)) (𝓝 z):=by
  obtain ⟨n,hn,u,hu⟩:=actualOldThreeFormRealHarmonicRange432 z
  let v:HistFace 2→ℂ:=Complex.I⁻¹ • u
  refine ⟨n,hn,v,?_⟩
  have h:=actualOldExteriorSlopeVector432 2 n v
  rw [actualOldExteriorWedgeScalar432,Matrix.smul_mulVec] at h
  change Tendsto _ _ (𝓝 (Complex.I • (actualOldExteriorLinearWedge432 2
    (fun i=>(n i:ℂ))).mulVec (Complex.I⁻¹ • u))) at h
  rw [Matrix.mulVec_smul,hu,smul_smul,mul_inv_cancel₀ Complex.I_ne_zero,one_smul] at h
  simpa only [Matrix.mulVec_smul] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldThreeFormHarmonicApproximation432
