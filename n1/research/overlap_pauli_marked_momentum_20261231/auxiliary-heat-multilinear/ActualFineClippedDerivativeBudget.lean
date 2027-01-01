import ActualFineSlackDerivativeBudget

/-! The actual grouped 12×12 site-block radial truncation has uniform
ambient six-real-derivative bounds at embedded fine SU2 fields. All
compactness here is in one fixed spin-color block, never in the
growing lattice array. No nonlinear angle chart or read-set moment
is silently inferred from an ambient op-norm derivative bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix YM.CF
open LocalHeat.Radial
open scoped BigOperators Matrix.Norms.L2Operator ContDiff
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def blockCoordinateCost : ℝ :=
  ∑ p:Fiber,∑ q:Fiber,‖Matrix.single p q (1:ℂ)‖

theorem blockCoordinateCost_nonneg : 0≤blockCoordinateCost := by unfold blockCoordinateCost; positivity

theorem siteBlock_opNorm_le (A:FieldOp N) (x y:Paper.Lattice N) :
    ‖siteBlock A x y‖≤blockCoordinateCost*‖A‖ := by
  have he : siteBlock A x y=∑ p:Fiber,∑ q:Fiber,(siteBlock A x y p q) • Matrix.single p q (1:ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (siteBlock A x y)]
    simp
  calc
    _=‖∑ p:Fiber,∑ q:Fiber,(siteBlock A x y p q) • Matrix.single p q (1:ℂ)‖ := congrArg norm he
    _≤∑ p:Fiber,∑ q:Fiber,‖(siteBlock A x y p q) • Matrix.single p q (1:ℂ)‖ :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun p _=>norm_sum_le _ _)
    _≤∑ p:Fiber,∑ q:Fiber,‖A‖*‖Matrix.single p q (1:ℂ)‖ := by
      apply Finset.sum_le_sum; intro p _
      apply Finset.sum_le_sum; intro q _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_entry A (x,p) (y,q)) (norm_nonneg _)
    _=_ := by rw [mul_comm]; unfold blockCoordinateCost; simp_rw [Finset.mul_sum]

theorem extractSiteBlock_norm_le (x y:Paper.Lattice N) :
    ‖extractSiteBlock x y‖≤blockCoordinateCost :=
  ContinuousLinearMap.opNorm_le_bound _ blockCoordinateCost_nonneg fun A=>siteBlock_opNorm_le A x y

def rawFineUnclippedBlock (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) (U:RawFine N) : SiteBlock :=
  siteBlock (rawFineSlackPower cut k U) x y

theorem rawFineUnclippedBlock_contDiff (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) :
    ContDiff ℝ ∞ (rawFineUnclippedBlock cut k x y) :=
  (extractSiteBlock x y).contDiff.comp (rawFineSlackPower_contDiff cut k)

theorem actual_fineUnclippedBlock_sixBound (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:GaugeField (N*2)) : SixBound (rawFineUnclippedBlock cut k x y) (embedRaw U)
      (blockCoordinateCost*finePowerCost k) := by
  intro m hm
  apply ((extractSiteBlock x y).norm_iteratedFDeriv_comp_left
    (rawFineSlackPower_contDiff cut k).contDiffAt
    (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).trans
  exact mul_le_mul (extractSiteBlock_norm_le x y)
    (actual_fineSlackPower_sixBound cut U k m hm) (norm_nonneg _) blockCoordinateCost_nonneg

theorem actual_fineUnclippedBlock_base (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:GaugeField (N*2)) : ‖rawFineUnclippedBlock cut k x y (embedRaw U)‖≤
      blockCoordinateCost*(2:ℝ)^k := by
  unfold rawFineUnclippedBlock rawFineSlackPower
  rw [rawFineSlack_exact]
  exact (siteBlock_opNorm_le _ x y).trans
    (mul_le_mul_of_nonneg_left
      ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (slack_norm_unrestricted cut (fermionLinks U)) _))
      blockCoordinateCost_nonneg)

/-- Fixed block compactness: there exists ONE derivative cap per
group size k for the entire relevant radius in the fixed twelve-by-twelve
complex spin-color matrix domain (144 complex coordinates). There is
no N, no field array, and no cut in the existence statement. -/
theorem radial_six_fixed_block_cap (k:ℕ) : ∃ M:ℝ, 0≤M ∧
    ∀ B:SiteBlock, ‖B‖≤blockCoordinateCost*(2:ℝ)^k →
      ∀ m:ℕ, m≤6 → ‖iteratedFDeriv ℝ m (radialTrunc (innerRadiusSq k)) B‖≤M := by
  let R:=blockCoordinateCost*(2:ℝ)^k
  let K:=Metric.closedBall (0:SiteBlock) R
  let F:=fun B:SiteBlock=>∑ m∈Finset.range 7,‖iteratedFDeriv ℝ m (radialTrunc (innerRadiusSq k)) B‖
  have hF:Continuous F := continuous_finsetSum _ fun m _=>
    ((radialTrunc_contDiff _).continuous_iteratedFDeriv
      (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).norm
  have hc:IsCompact K := isCompact_closedBall _ _
  obtain ⟨M,hM⟩:=hc.bddAbove_image hF.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro B hB m hm
  have hb:B∈K := by change B∈Metric.closedBall (0:SiteBlock) R; apply Metric.mem_closedBall.mpr; rwa [dist_zero_right]
  have hm':m∈Finset.range 7 := Finset.mem_range.mpr (by omega)
  calc
    _≤F B := Finset.single_le_sum (fun j _=>norm_nonneg _) hm'
    _≤M := hM ⟨B,hb,rfl⟩
    _≤max M 0 := le_max_left _ _

def rawFineClippedBlock (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) (U:RawFine N) : SiteBlock :=
  radialTrunc (innerRadiusSq k) (rawFineUnclippedBlock cut k x y U)

theorem rawFineClippedBlock_exact (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:GaugeField (N*2)) :
    rawFineClippedBlock cut k x y (embedRaw U)=clippedSlackBlock cut (fermionLinks U) k x y := by
  unfold rawFineClippedBlock rawFineUnclippedBlock rawFineSlackPower clippedSlackBlock
  rw [rawFineSlack_exact]

theorem rawFineClippedBlock_contDiff (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) :
    ContDiff ℝ ∞ (rawFineClippedBlock cut k x y) :=
  (radialTrunc_contDiff _).comp (rawFineUnclippedBlock_contDiff cut k x y)

def blockInnerCost (k:ℕ) : ℝ := 1+blockCoordinateCost*finePowerCost k
theorem blockInnerCost_one_le (k:ℕ) : 1≤blockInnerCost k := by
  unfold blockInnerCost
  linarith [mul_nonneg blockCoordinateCost_nonneg (finePowerCost_nonneg k)]

/-- Actual ambient six-derivative bound, uniformly for all physical
fine arrays (including outside regular support). The cap Mₖ is
existential, but fixed-dimensional, and its dependence is only on k. -/
theorem actual_fineClippedBlock_sixBound (k:ℕ) : ∃ M:ℝ,0≤M ∧
    ∀ (N:ℕ+) (cut x y:Paper.Lattice N) (U:GaugeField (N*2))
      (m:ℕ),m≤6→
    ‖iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) (embedRaw U)‖≤
      (m.factorial:ℝ)*M*(blockInnerCost k)^m := by
  obtain ⟨M,hM,h⟩:=radial_six_fixed_block_cap k
  refine ⟨M,hM,?_⟩
  intro N cut x y U m hm
  apply norm_iteratedFDeriv_comp_le (radialTrunc_contDiff _) (rawFineUnclippedBlock_contDiff cut k x y)
    (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _) (embedRaw U)
  · intro i hi
    exact h _ (actual_fineUnclippedBlock_base cut k x y U) i (hi.trans hm)
  · intro i hi hi'
    apply (actual_fineUnclippedBlock_sixBound cut k x y U i (hi'.trans hm)).trans
    calc
      _≤blockInnerCost k := by unfold blockInnerCost; linarith
      _≤(blockInnerCost k)^i := by
        simpa only [pow_one] using pow_le_pow_right₀ (blockInnerCost_one_le k) hi

/-- HS output bound for every actual multilinear ambient derivative
evaluation, including mixed independent raw directions. -/
theorem hsNorm_le_twelve_opNorm (A:SiteBlock) : hsNorm A≤12*‖A‖ := by
  have h:hsSq A≤(12*‖A‖)^2 := by
    unfold hsSq
    calc
      _≤∑ p:Fiber,∑ q:Fiber,‖A‖^2 := by
        apply Finset.sum_le_sum; intro p _
        apply Finset.sum_le_sum; intro q _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_entry A p q) _
      _=_ := by simp [Fintype.card_prod]; ring
  rw [←hsNorm_sq] at h
  exact (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp h

theorem actual_clipped_ambient_direction_budget (k:ℕ) : ∃ M:ℝ,0≤M ∧
    ∀ (N:ℕ+) (cut x y:Paper.Lattice N) (U:GaugeField (N*2))
      (m:ℕ),m≤6→∀ V:Fin m→RawFine N,
    hsNorm ((iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) (embedRaw U)) V)≤
      12*((m.factorial:ℝ)*M*(blockInnerCost k)^m)*∏ j,‖V j‖ := by
  obtain ⟨M,hM,h⟩:=actual_fineClippedBlock_sixBound k
  refine ⟨M,hM,?_⟩
  intro N cut x y U m hm V
  apply (hsNorm_le_twelve_opNorm _).trans
  have ha:= (iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) (embedRaw U)).le_opNorm V
  calc
    _≤12*(‖iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) (embedRaw U)‖*∏ j,‖V j‖) :=
      mul_le_mul_of_nonneg_left ha (by norm_num)
    _≤_ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h N cut x y U m hm) (by norm_num)) (by positivity)

#print axioms extractSiteBlock_norm_le
#print axioms actual_fineUnclippedBlock_sixBound
#print axioms radial_six_fixed_block_cap
#print axioms rawFineClippedBlock_exact
#print axioms rawFineClippedBlock_contDiff
#print axioms actual_fineClippedBlock_sixBound
#print axioms actual_clipped_ambient_direction_budget
end Step18Aux.LocalHeat.Derivative
