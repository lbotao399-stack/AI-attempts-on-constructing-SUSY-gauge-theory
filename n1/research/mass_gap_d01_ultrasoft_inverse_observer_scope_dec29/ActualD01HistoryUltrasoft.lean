import XuGap.ActualD01IntegratedVariation
import XuGap.ActualD01HistoryDiscrepancyColumn
namespace XuGap.ActualD01HistoryUltrasoft
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualD01HistoryHighBound
open ActualD01PhysicalHeightDensity ActualD01PhysicalVariation ActualD01IntegratedVariation
open ActualD01SpectralProjection ActualD01PhysicalRowNorm ActualD01HistoryDiscrepancyColumn
open ActualD01EnergyFilterBound ActualU2VacuumLaw ActualU2NativeQuaternionicBasis
variable {n:ℕ} [NeZero n]
/-- Native finite orthogonal mask contracts the actual Euclidean row norm. -/
theorem row_mask_contraction (U:Config n) (keep:ℝ → Bool) (g:Slot n → ℂ):
    ‖rowEuc (g ᵥ*energyMask U keep)‖≤‖rowEuc g‖ := by
  let E:=energyMask U keep
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hEn:‖E‖≤1:=projection_norm_le E (energyMask_idempotent U _) hEs
  have hd:Matrix.toEuclideanLin (star E) (cvec (rowEuc g))=cvec (rowEuc (g ᵥ* E)):=by
    ext i
    simp only [Matrix.toEuclideanLin_apply,cvec_apply,rowEuc_apply]
    change (star E*ᵥ fun j=>star (g j)) i=star ((g ᵥ* E) i)
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,star_sum,star_mul,mul_comm]
  change ‖rowEuc (g ᵥ*E)‖≤_
  rw [←conjugate_norm (rowEuc (g ᵥ*E)),←hd,hEs]
  calc
    _≤‖E‖*‖cvec (rowEuc g)‖:=Matrix.l2_opNorm_mulVec _ _
    _≤_:=by rw [conjugate_norm]; nlinarith [norm_nonneg (rowEuc g)]
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
/-- Original distinct positive-height two-word variation on one actual held
joint history. No spectral enumeration assumed measurable in this definition. -/
def historyLowVariation (q:ℝ) (f g:Ω → r.slots → ℂ) (ω:Ω):ℝ:=
  ∑ c∈actualHeightSet r (h.links ω) q,
    ‖historyDensity r h 2 (fun w=>![f w ᵥ*heightProjection (h.links w) c,g w]) ω‖
/-- Original p0-weighted full inverse budget on the same fine marginal. The
matrix inverse on singular is never used as a physical propagation. -/
def fullInverseBudget (f:Ω → r.slots → ℂ) (ω:Ω):ℝ:=
  liftedVacuumDensity r h ω*‖rowEuc (f ω ᵥ*(overlap (h.links ω))⁻¹)‖^2
theorem history_low_variation_nonneg (q:ℝ) (f g:Ω → r.slots → ℂ) (ω:Ω):
    0≤historyLowVariation r h q f g ω:=Finset.sum_nonneg fun _ _=>norm_nonneg _
theorem full_inverse_budget_nonneg (f:Ω → r.slots → ℂ) (ω:Ω):0≤fullInverseBudget r h f ω:=
  mul_nonneg (lifted_vacuum_nonnegative r h ω) (sq_nonneg _)
/-- Actual pointwise original low-height total variation is controlled by a
full inverse budget, not by a changed mass or an independent gauge law. -/
theorem history_low_variation_full_budget (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (ω:Ω):
    historyLowVariation r h q f g ω≤q/2*(fullInverseBudget r h f ω+fullInverseBudget r h g ω) := by
  let U:=h.links ω
  let f₀:r.gaugeConfig → r.slots → ℂ:=fun _=>f ω
  let g₀:r.gaugeConfig → r.slots → ℂ:=fun _=>g ω
  have hv:=raw_low_young_bound r q hq hq1 f₀ g₀ (fun _=>hf ω) (fun _=>hg ω) U
  change historyLowVariation r h q f g ω≤_ at hv
  apply hv.trans
  have hfn:‖rowEuc (f ω ᵥ*((overlap U)⁻¹*lowProjection U q))‖≤‖rowEuc (f ω ᵥ*(overlap U)⁻¹)‖:=by
    rw [←Matrix.vecMul_vecMul]
    exact row_mask_contraction U _ _
  have hgn:‖rowEuc (g ω ᵥ*((overlap U)⁻¹*lowProjection U q))‖≤‖rowEuc (g ω ᵥ*(overlap U)⁻¹)‖:=by
    rw [←Matrix.vecMul_vecMul]
    exact row_mask_contraction U _ _
  have hfs:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn 2) (originalVacuumDensity_nonneg r U)
  have hgs:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgn 2) (originalVacuumDensity_nonneg r U)
  exact mul_le_mul_of_nonneg_left (add_le_add hfs hgs) (by positivity)
/-- Quantitative transfer of the ACTUAL same-history positive row budgets. The
actual analytic Probe bound and finite-source measurability are explicit premises. -/
theorem integrated_history_low_full_budget (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hF:Integrable (fullInverseBudget r h f) h.law)
    (hG:Integrable (fullInverseBudget r h g) h.law)
    (hV:AEStronglyMeasurable (historyLowVariation r h q f g) h.law):
    (∫ ω,historyLowVariation r h q f g ω ∂h.law)≤
      q/2*((∫ ω,fullInverseBudget r h f ω ∂h.law)+(∫ ω,fullInverseBudget r h g ω ∂h.law)) := by
  let w:=fun ω=>q/2*(fullInverseBudget r h f ω+fullInverseBudget r h g ω)
  have hw:Integrable w h.law:=(hF.add hG).const_mul _
  have hle:∀ ω,historyLowVariation r h q f g ω≤w ω:=history_low_variation_full_budget r h q hq hq1 f g hf hg
  have hi:Integrable (historyLowVariation r h q f g) h.law:=by
    apply hw.mono' hV
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (history_low_variation_nonneg r h q f g ω)]
    exact hle ω
  calc
    _≤∫ ω,w ω ∂h.law:=integral_mono hi hw hle
    _=_:=by dsimp [w]; rw [integral_const_mul,integral_add hF hG]
/-- Finer auxiliary height q=a*ε/β only. This theorem does not replace the
original physical height q=a*δ or assert a whole U09 low-tail theorem. -/
theorem actual_ultrasoft_mass_budget (a β ε C:ℝ) (ha:0<a) (hb:0<β) (he:0≤ε)
    (hq1:a*ε/β≤1) (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hF:Integrable (fullInverseBudget r h f) h.law)
    (hG:Integrable (fullInverseBudget r h g) h.law)
    (hV:AEStronglyMeasurable (historyLowVariation r h (a*ε/β) f g) h.law)
    (hM₁:(∫ ω,fullInverseBudget r h f ω ∂h.law)≤C*β/a)
    (hM₂:(∫ ω,fullInverseBudget r h g ω ∂h.law)≤C*β/a):
    (∫ ω,historyLowVariation r h (a*ε/β) f g ω ∂h.law)≤C*ε := by
  have hq:0≤a*ε/β:=div_nonneg (mul_nonneg ha.le he) hb.le
  apply (integrated_history_low_full_budget r h _ hq hq1 f g hf hg hF hG hV).trans
  calc
    _≤(a*ε/β)/2*(C*β/a+C*β/a):=mul_le_mul_of_nonneg_left (add_le_add hM₁ hM₂) (by positivity)
    _=_:=by field_simp [ne_of_gt ha,ne_of_gt hb]; ring
#print axioms row_mask_contraction
#print axioms history_low_variation_nonneg
#print axioms full_inverse_budget_nonneg
#print axioms history_low_variation_full_budget
#print axioms integrated_history_low_full_budget
#print axioms actual_ultrasoft_mass_budget
end
end XuGap.ActualD01HistoryUltrasoft
