import OrbitDual

/-! # Projected residuals for integrable retained marks

The normalized vacuum is bounded almost everywhere. Consequently a
retained operator requires only an integrable operator norm. For a
finite trajectory the bound follows from the vacuum envelope and
the almost everywhere recursion at the observing level.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

section Retained
variable {N : Side} {v w : OrbitVector N} {F : Orbit N → FC (Single N)} {b : ℝ}

theorem retained_integrable_of_vector_bound
    (hv : AEStronglyMeasurable v (city N)) (hF : Integrable F (city N))
    (hb : ∀ᵐ u ∂city N, ‖v u‖ ≤ b) :
    Integrable (fun u => acts (F u) (v u)) (city N) := by
  let K := fun p : FC (Single N) × Phys N => acts p.1 p.2
  have hx : Continuous K := (acts_cont.comp continuous_fst).clm_apply continuous_snd
  refine Integrable.mono' (hF.norm.mul_const b) ?_ ?_
  · change AEStronglyMeasurable (K ∘ fun u => (F u,v u)) (city N)
    exact Continuous.comp_aestronglyMeasurable (g:=K) hx (hF.aestronglyMeasurable.prodMk hv)
  filter_upwards [hb] with u hu
  refine ((acts (F u)).le_opNorm (v u)).trans ?_
  simpa only [acts,Matrix.l2_opNorm_toEuclideanCLM] using
    mul_le_mul_of_nonneg_left hu (norm_nonneg (F u))

theorem orbit_projected_error_integrable (hw : Integrable w (city N))
    (hv : AEStronglyMeasurable v (city N)) (hF : Integrable F (city N))
    (hb : ∀ᵐ u ∂city N, ‖(orbitValue v)⁻¹ • v u‖ ≤ b) :
    ‖orbitValue w / orbitValue v - retainedRatio v F‖ ≤
      orbitNorm (fun u => w u - acts (F u) (v u)) / ‖orbitValue v‖ := by
  by_cases hz : orbitValue v = 0
  · simp only [retainedRatio,hz,div_zero,sub_zero,norm_zero,le_refl]
  have hbound : ∀ᵐ u ∂city N, ‖v u‖ ≤ ‖orbitValue v‖ * b := by
    filter_upwards [hb] with u hu
    rwa [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hz)] at hu
  have hdiff : orbitValue w - orbitValue (fun u => acts (F u) (v u)) =
      orbitValue (fun u => w u - acts (F u) (v u)) := by
    have hc : Integrable (fun u => beamZ N (w u)) (city N) :=
      (contraction N).integrable_comp hw
    have hd : Integrable (fun u => beamZ N (acts (F u) (v u))) (city N) :=
      (contraction N).integrable_comp (retained_integrable_of_vector_bound hv hF hbound)
    unfold orbitValue
    rw [← integral_sub hc hd]
    exact integral_congr_ae (ae_of_all _ fun u => (inner_sub_right _ _ _).symm)
  rw [retainedRatio,← sub_div,hdiff,norm_div]
  exact div_le_div_of_nonneg_right (orbitNorm_value _) (norm_nonneg _)

theorem orbit_projected_error_L1 (hw : Integrable w (city N))
    (hv : AEStronglyMeasurable v (city N))
    (hb : ∀ᵐ u ∂city N, ‖(orbitValue v)⁻¹ • v u‖ ≤ b)
    (Z : Orbit N →₁[city N] FC (Single N)) :
    ‖orbitValue w / orbitValue v - retainedFunctional v hv hb Z‖ ≤
      orbitNorm (fun u => w u - acts (Z u) (v u)) / ‖orbitValue v‖ := by
  rw [retainedFunctional_apply]
  exact orbit_projected_error_integrable hw hv (L1.integrable_coeFn Z) hb

end Retained

variable {B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable (P : Grasp Y B δ) (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))
    (clip : RG.Clip) (β : ℝ) (q : RG.BudgetPoint) (k : ℕ)

variable {A : Orbit (mid (a k) B) → Pane (mid (a k) B)}
    (hr : Roof (mid (a k) B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
    (hs : P.roundZ ≤ (mid (a k) B).val)
    (hf : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitValue (step i W) = orbitValue W)
    (v : ∀ i, OrbitVector (mid (a i) B))
    (h : ∀ i < k, ∀ u w, u =ᵐ[city _] w → step i u =ᵐ[city _] step i w)
    (h0 : ∀ u, v k u = bareVector P clip β q.threshold u.1)
    (htower : ∀ i < k, v i =ᵐ[city _] step i (v (i+1)))
    {i : ℕ} (hi : i ≤ k)

include hr ht hu he hs hf v h h0 htower hi

theorem orbit_level_normalized_bound :
    ∃ b : ℝ, ∀ᵐ u ∂city _, ‖(orbitValue (v i))⁻¹ • v i u‖ ≤ b := by
  obtain ⟨C,hC⟩ := (orbit_marked P a step clip β q k hr ht hu he hs hf hi (tame_const 1)).1.cost
  refine ⟨‖(orbitValue (v i))⁻¹‖ * C,?_⟩
  filter_upwards [downMark_agrees P a step clip β q k v h h0 htower hi] with u hu
  rw [norm_smul,← hu]
  exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _)

variable {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)} (ho : Tame O)
include ho

theorem orbit_expectation_retained_integrable
    {F : Orbit (mid (a i) B) → FC (Single (mid (a i) B))}
    (hF : Integrable F (city _)) :
    ‖expectation 0 (actionCutoff q.threshold β (flowAction clip)) O - retainedRatio (v i) F‖ ≤
      orbitNorm (fun u => downMark P a step clip β q k i O u - acts (F u) (v i u)) /
        ‖orbitValue (v i)‖ := by
  rw [← orbit_expectation P a step clip β q k hr ht hu he hs hf v h h0 htower hi ho]
  obtain ⟨_,hb⟩ := orbit_level_normalized_bound P a step clip β q k hr ht hu he hs hf
    v h h0 htower hi
  have hv := orbit_level_integrable P a step clip β q k hr ht hu he hs hf v h h0 htower hi
  refine orbit_projected_error_integrable ?_ hv.aestronglyMeasurable hF hb
  have hw := (orbit_marked P a step clip β q k hr ht hu he hs hf hi ho).1
  obtain ⟨C,hC⟩ := hw.cost
  exact Integrable.of_bound hw.meas.aestronglyMeasurable C (ae_of_all _ hC)

theorem orbit_expectation_retained_L1
    (hv : AEStronglyMeasurable (v i) (city _)) {b : ℝ}
    (hb : ∀ᵐ u ∂city _, ‖(orbitValue (v i))⁻¹ • v i u‖ ≤ b)
    (Z : Orbit (mid (a i) B) →₁[city _] FC (Single (mid (a i) B))) :
    ‖expectation 0 (actionCutoff q.threshold β (flowAction clip)) O -
      retainedFunctional (v i) hv hb Z‖ ≤
      orbitNorm (fun u => downMark P a step clip β q k i O u - acts (Z u) (v i u)) /
        ‖orbitValue (v i)‖ := by
  rw [retainedFunctional_apply]
  exact orbit_expectation_retained_integrable P a step clip β q k hr ht hu he hs hf
    v h h0 htower hi ho (L1.integrable_coeFn Z)

end
end Paper.Occupied
