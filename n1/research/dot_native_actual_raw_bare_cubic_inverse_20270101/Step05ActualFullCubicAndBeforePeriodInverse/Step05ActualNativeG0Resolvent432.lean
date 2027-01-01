import Step05ActualNativeG0Weighted432
import Step05ActualNativeG0UniformEnergy432
import Step05ActualNativeL0FromX0Energy432
import OriginalActualResolventExponential851

/-! True original pre-period G0 inverse, with same fixed positive
L^-2 spectral floor and actual Rfine incidence. No selected-window
or generic inverse callback from the physical construction. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851 XuGap.ActualPrincipalPathPower851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance g0ResN:NeZero N.val:=⟨N.ne_zero⟩
local instance g0ResM:NeZero M.val:=⟨M.ne_zero⟩
local instance g0ResMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "K" => RawTopOriginalGaugeSite432 N

theorem rawTopNativeG0SpectralFloorCeiling432(step:ActualOrdinaryHistoryStep):
    (rawTopOriginalG0432 N step-((step.L:ℝ)⁻¹)^2•(1:Matrix K K ℝ)).PosSemidef ∧
      ((20:ℝ)•(1:Matrix K K ℝ)-rawTopOriginalG0432 N step).PosSemidef:=by
  classical
  let G0:=rawTopOriginalG0432 N step
  let α:=((step.L:ℝ)⁻¹)^2
  have hL:(1:ℝ)≤step.L:=by exact_mod_cast step.hL
  have hα:0≤α∧α≤1:=by
    refine ⟨sq_nonneg _,?_⟩
    unfold α
    have hInv:(step.L:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ hL
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) hInv
  constructor
  · change (G0-α•1).PosSemidef
    have he:G0-α•1=(rawTopOriginalRfine432 N)ᵀ*rawTopOriginalRfine432 N:=by unfold G0 rawTopOriginalG0432;abel
    rw [he]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self (rawTopOriginalRfine432 N)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · have hG:= (rawTopActualG0Positive432 (N:=N) step).isHermitian
      exact (Matrix.isHermitian_one.smul (by simp)).sub hG
    · intro q
      have hR:=rawTopNativeRfineEnergy432 (N:=N) q
      unfold rawTopNativeSqEnergy432 at hR
      have hG:q⬝ᵥ(G0*ᵥq)=∑i,((rawTopOriginalRfine432 N)*ᵥq) i^2+α*∑i,q i^2:=by
        unfold G0 rawTopOriginalG0432
        rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,
          ←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
        unfold dotProduct
        simp_rw [←pow_two]
        rfl
      have hp:0≤∑i:K,q i^2:=by positivity
      have hs:α*(∑i:K,q i^2)≤∑i:K,q i^2:=by simpa using mul_le_mul_of_nonneg_right hα.2 hp
      simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
        smul_eq_mul]
      change 0≤20*(q⬝ᵥq)-q⬝ᵥ(G0*ᵥq)
      rw [hG]
      have he:q⬝ᵥq=∑i:K,q i^2:=by unfold dotProduct;simp_rw [pow_two]
      rw [he]
      linarith

theorem rawTopNativeG0UniformBeforePeriodInverse432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(ρ:ℝ)(hρ:0<ρ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let B:=144*(Real.exp ρ)^2+((step.L:ℝ)⁻¹)^2
    let m:=((step.L:ℝ)⁻¹)^2
    let W:=1+B/20
    let q:=(20-m)/20
    let γ:=splitRate ρ W q
    0<γ∧∀i j:K,|((rawTopOriginalG0432 N step)⁻¹) i j|≤
      (20:ℝ)⁻¹*splitConstant ρ W q*Real.exp (-γ*dist (a i) (a j)):=by
  intro a B m W q γ
  have hL:(1:ℝ)≤step.L:=by exact_mod_cast step.hL
  have hm:0<m:=by unfold m;positivity
  have hm1:m≤1:=by
    unfold m
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hL)
  have hM:m<20:=by linarith
  have hB:0≤B:=by unfold B;positivity
  have hW:1≤W:=by unfold W;linarith [div_nonneg hB (by norm_num:(0:ℝ)≤20)]
  have hq:0<q:=by unfold q; exact div_pos (by linarith) (by norm_num)
  have hq1:q<1:=by unfold q;linarith
  have hγ:0<γ:=actualSplitRatePositive ρ W q hρ hW hq hq1
  obtain ⟨hFloor,hCeiling⟩:=rawTopNativeG0SpectralFloorCeiling432 N step
  have hRow:∀i:K,∑j:K,weightAbs (fun i j=>dist (a i) (a j)) ρ (rawTopOriginalG0432 N step) i j≤B:=
    by simpa only [weightAbs,rawTopNativeRectWeight432,mul_comm] using (rawTopNativeG0WeightedRowsCols432 N M step hNM ρ hρ.le).1
  refine ⟨hγ,?_⟩
  intro i j
  have h:=actualResolventUniformExp (rawTopOriginalG0432 N step) m 20 0 hm hM (by norm_num)
    hFloor hCeiling (fun i j=>dist (a i) (a j)) ρ B hρ hB (fun _=>dist_self _) (fun _ _=>dist_nonneg)
    (fun _ _ _=>dist_triangle _ _ _) hRow i j
  simpa only [zero_smul,add_zero] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0SpectralFloorCeiling432
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0UniformBeforePeriodInverse432
