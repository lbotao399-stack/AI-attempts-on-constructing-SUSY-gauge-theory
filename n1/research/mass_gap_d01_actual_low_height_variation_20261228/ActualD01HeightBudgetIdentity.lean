import XuGap.ActualD01PhysicalVariation
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01HeightBudgetIdentity
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection ActualD01PhysicalRowNorm
open ActualD01HeightSourceBound ActualU1PolaritySpectralU01 ActualD01PhysicalVariation ActualU2NativeQuaternionicBasis
variable {n:ℕ} [NeZero n]
theorem mask_dual_norm_sq (U:Config n) (keep:ℝ → Bool) (f:Slot n → ℂ):
    ‖rowEuc (f ᵥ* ((overlap U)⁻¹*energyMask U keep))‖^2=
    ∑ i:Slot n, if keep (energyEigen U i) then
      ‖(Matrix.toEuclideanLin (star (energyFrame U)) (Matrix.toEuclideanLin (star ((overlap U)⁻¹)) (cvec (rowEuc f)))) i‖^2
      else 0 := by
  let B:Op n:=(overlap U)⁻¹*energyMask U keep
  let V:=energyFrame U
  let x:=Matrix.toEuclideanLin (star V) (Matrix.toEuclideanLin (star ((overlap U)⁻¹)) (cvec (rowEuc f)))
  have hh:Matrix.toEuclideanLin (star B) (cvec (rowEuc f))=cvec (rowEuc (f ᵥ* B)):=by
    ext i
    simp only [Matrix.toEuclideanLin_apply,cvec_apply,rowEuc_apply]
    change (star B*ᵥ fun j=>star (f j)) i=star ((f ᵥ* B) i)
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,star_sum,star_mul,mul_comm]
  change ‖rowEuc (f ᵥ* B)‖^2=∑ i, if keep (energyEigen U i) then ‖x i‖^2 else 0
  rw [←conjugate_norm (rowEuc (f ᵥ*B)),←hh]
  have hb:star B=energyMask U keep*star ((overlap U)⁻¹):=by
    dsimp [B]
    rw [star_mul,energyMask_selfadjoint U keep]
  rw [hb,euc_mul]
  unfold energyMask spec
  rw [euc_mul,euc_mul,unitary_euc_norm _ (energyFrame_unitary_left U),PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖(Matrix.toEuclideanLin (Matrix.diagonal (fun j:Slot n=>((if keep (energyEigen U j) then 1 else 0:ℝ):ℂ))) x) i‖^2=_
  change ‖(Matrix.diagonal (fun j:Slot n=>((if keep (energyEigen U j) then 1 else 0:ℝ):ℂ))*ᵥ(fun j=>x j)) i‖^2=_
  rw [Matrix.mulVec_diagonal]
  by_cases h:keep (energyEigen U i)=true <;> simp [h]
theorem height_budget_low_identity (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) (q:ℝ) (hq:0≤q) (f:r.slots → ℂ):
    actualHeightBudget r U (actualHeightSet r U q) f=
    ‖rowEuc (f ᵥ* ((overlap U)⁻¹*lowProjection U q))‖^2 := by
  let x:=Matrix.toEuclideanLin (star (energyFrame U)) (Matrix.toEuclideanLin (star ((overlap U)⁻¹)) (cvec (rowEuc f)))
  unfold actualHeightBudget physicalInverseRowNorm heightProjection lowProjection
  simp_rw [mask_dual_norm_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [decide_eq_true_eq]
  change (∑ c∈actualHeightSet r U q,if energyEigen U i=c^2 then ‖x i‖^2 else 0) =
    if 0<energyEigen U i ∧ energyEigen U i≤q^2 then ‖x i‖^2 else 0
  by_cases h:0<energyEigen U i ∧ energyEigen U i≤q^2
  · rw [if_pos h]
    let c:=Real.sqrt (energyEigen U i)
    have hc:c^2=energyEigen U i:=Real.sq_sqrt (energy_eigen_nonnegative U i)
    have hcpos:0<c:=Real.sqrt_pos.2 h.1
    have hcq:c≤q:=by nlinarith [sq_nonneg (q-c)]
    have hmem:c∈actualHeightSet r U q:=Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hcpos,hcq⟩
    rw [Finset.sum_eq_single c]
    · rw [if_pos hc.symm]
    · intro d hd hdc
      have hdpos:0<d:=(Finset.mem_filter.mp hd).2.1
      have he:energyEigen U i≠d^2:=by intro he; apply hdc; nlinarith
      rw [if_neg he]
    · intro hn; exact (hn hmem).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro c hc
    have hp:0<c∧c≤q:=(Finset.mem_filter.mp hc).2
    have he:energyEigen U i≠c^2:=by
      intro he; apply h; rw [he]; constructor <;> nlinarith
    rw [if_neg he]
#print axioms mask_dual_norm_sq
#print axioms height_budget_low_identity
end
end XuGap.ActualD01HeightBudgetIdentity
