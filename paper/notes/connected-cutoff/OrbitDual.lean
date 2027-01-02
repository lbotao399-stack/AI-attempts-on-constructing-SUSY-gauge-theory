import OrbitRetained

/-! # The retained Fock reading as a bounded functional on integrable operator marks

A uniform bound on the normalized Fock vector suffices. No pointwise bound
on the test operator or separability hypothesis is needed. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N : Side}
local notation "Ops" => FC (Single N)
local notation "Marks" => Orbit N →₁[city N] Ops

theorem retainedRatio_normalized (v : OrbitVector N) (F : Orbit N → Ops) :
    retainedRatio v F = ∫ u,
      beamZ N (acts (F u) ((orbitValue v)⁻¹ • v u)) ∂city N := by
  change (∫ u, beamZ N (acts (F u) (v u)) ∂city N) / orbitValue v = _
  rw [div_eq_mul_inv,mul_comm,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [map_smul,beamZ,inner_smul_right]

section Pair
variable (w : OrbitVector N) (hw : AEStronglyMeasurable w (city N)) {b : ℝ}
    (hb : ∀ᵐ u ∂city N, ‖w u‖ ≤ b)

include hb in
private theorem pair_bound (F : Orbit N → Ops) :
    ∀ᵐ u ∂city N, ‖beamZ N (acts (F u) (w u))‖ ≤ b * ‖F u‖ := by
  filter_upwards [hb] with u hu
  refine (norm_inner_le_norm (mateK _) (acts (F u) (w u)) (𝕜:=ℂ)).trans ?_
  rw [(Dial.tickB _).2,one_mul,mul_comm]
  refine ((acts (F u)).le_opNorm (w u)).trans ?_
  simpa only [acts,Matrix.l2_opNorm_toEuclideanCLM] using
    mul_le_mul_of_nonneg_left hu (norm_nonneg (F u))

include hw hb in
private theorem pair_integrable (F : Marks) :
    Integrable (fun u => beamZ N (acts (F u) (w u))) (city N) := by
  let K := fun p : Ops × Phys N => inner ℂ (mateK N) (acts p.1 p.2)
  have hx : Continuous K :=
    continuous_const.inner ((acts_cont.comp continuous_fst).clm_apply continuous_snd)
  refine Integrable.mono' ((L1.integrable_coeFn F).norm.const_mul b) ?_ (pair_bound w hb F)
  change AEStronglyMeasurable (K ∘ fun u => (F u,w u)) (city N)
  exact Continuous.comp_aestronglyMeasurable (g:=K) hx
    ((L1.aestronglyMeasurable_coeFn F).prodMk hw)

private def pairLinear (w : OrbitVector N) (hw : AEStronglyMeasurable w (city N))
    {b : ℝ} (hb : ∀ᵐ u ∂city N, ‖w u‖ ≤ b) : (Marks) →ₗ[ℂ] ℂ where
  toFun F := ∫ u, beamZ N (acts (F u) (w u)) ∂city N
  map_add' F G := by
    rw [← integral_add (pair_integrable w hw hb F) (pair_integrable w hw hb G)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add F G] with u hu
    simp only [hu,Pi.add_apply,act_add,beamZ,inner_add_right]
  map_smul' c F := by
    change (∫ u, beamZ N (acts ((c • F) u) (w u)) ∂city N) =
      c • ∫ u, beamZ N (acts (F u) (w u)) ∂city N
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c F] with u hu
    simp only [hu,Pi.smul_apply,act_smul,beamZ,inner_smul_right,smul_eq_mul]

private theorem pairLinear_bound (F : Marks) :
    ‖pairLinear w hw hb F‖ ≤ b * ‖F‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((L1.integrable_coeFn F).norm.const_mul b) (pair_bound w hb F)

private def pairCLM : (Marks) →L[ℂ] ℂ :=
  (pairLinear w hw hb).mkContinuous b (pairLinear_bound w hw hb)

private theorem pairCLM_norm : ‖pairCLM w hw hb‖ ≤ b := by
  obtain ⟨u,hu⟩ := hb.exists
  exact LinearMap.mkContinuous_norm_le (pairLinear w hw hb) ((norm_nonneg _).trans hu)
    (pairLinear_bound w hw hb)

end Pair

variable (v : OrbitVector N) (hv : AEStronglyMeasurable v (city N)) {b : ℝ}
    (hb : ∀ᵐ u ∂city N, ‖(orbitValue v)⁻¹ • v u‖ ≤ b)

/-- The normalized vacuum defines a continuous complex linear functional on all
integrable operator marks at this scale. -/
def retainedFunctional : (Marks) →L[ℂ] ℂ :=
  pairCLM (fun u => (orbitValue v)⁻¹ • v u) (hv.const_smul (orbitValue v)⁻¹) hb

theorem retainedFunctional_norm_le : ‖retainedFunctional v hv hb‖ ≤ b :=
  pairCLM_norm (fun u => (orbitValue v)⁻¹ • v u) (hv.const_smul (orbitValue v)⁻¹) hb

theorem retainedFunctional_apply (F : Marks) :
    retainedFunctional v hv hb F = retainedRatio v F :=
  (retainedRatio_normalized v F).symm

theorem retainedFunctional_toL1 {F : Orbit N → Ops} (hF : Integrable F (city N)) :
    retainedFunctional v hv hb (hF.toL1 F) = retainedRatio v F := by
  rw [retainedFunctional_apply,retainedRatio_normalized,retainedRatio_normalized]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toL1] with u hu
  rw [hu]


/-- Compensation before division. The partition can even vanish here. -/
def compensatedFunctional (c : ℂ) (bound : ∀ᵐ u ∂city N, ‖c • v u‖ ≤ b) : (Marks) →L[ℂ] ℂ :=
  pairCLM (fun u => c • v u) (hv.const_smul c) bound

theorem compensatedFunctional_norm_le (c : ℂ) (bound : ∀ᵐ u ∂city N, ‖c • v u‖ ≤ b) :
    ‖compensatedFunctional v hv c bound‖ ≤ b :=
  pairCLM_norm (fun u => c • v u) (hv.const_smul c) bound

theorem compensatedFunctional_toL1 (c : ℂ) (bound : ∀ᵐ u ∂city N, ‖c • v u‖ ≤ b)
    {F : Orbit N → Ops} (hF : Integrable F (city N)) :
    compensatedFunctional v hv c bound (hF.toL1 F) =
      c * orbitValue (fun u => acts (F u) (v u)) := by
  change (∫ u, beamZ N (acts (hF.toL1 F u) (c • v u)) ∂city N) =
    c * ∫ u, beamZ N (acts (F u) (v u)) ∂city N
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toL1] with u hu
  simp only [hu,map_smul,beamZ,inner_smul_right]

end
end Paper.Occupied
