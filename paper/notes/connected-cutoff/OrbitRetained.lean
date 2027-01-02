import OrbitBudget

/-! # Comparing a descended microscopic insertion with a mark at the observing scale

Both readings have the same partition function. The error uses only the
component of the residual along the distinguished Fock vector. -/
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

/-- On `denZ` this is definitionally the normalized reading of a retained operator. -/
def retainedRatio (v : OrbitVector N) (F : Orbit N → FC (Single N)) : ℂ :=
  orbitValue (fun u => acts (F u) (v u)) / orbitValue v

theorem retainedRatio_gram {m B L : Side} {j : ℕ} {o : Odd L.val}
    {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}
    (X : GramM (mid m B)) (P : Grasp Y B δ) (A : Scree.Loom (mid m B))
    (F : Orbit (mid m B) → FC (Single (mid m B))) :
    retainedRatio (denZ X P A) F =
      (∫ u, ((innerSL ℂ (mateK _)).comp (acts (F u))) (denZ X P A u) ∂city _) /
        partitionZ X P A := rfl

theorem retained_integrable (hv : Integrable v (city N))
    (hF : AEStronglyMeasurable F (city N)) (hb : ∀ᵐ u ∂city N, ‖F u‖ ≤ b) :
    Integrable (fun u => acts (F u) (v u)) (city N) := by
  have hx : Continuous (fun p : FC (Single N) × Phys N => acts p.1 p.2) :=
    (acts_cont.comp continuous_fst).clm_apply continuous_snd
  refine Integrable.mono' (hv.norm.const_mul b) ?_ ?_
  · let K := fun p : FC (Single N) × Phys N => acts p.1 p.2
    change AEStronglyMeasurable (K ∘ fun u => (F u,v u)) (city N)
    exact Continuous.comp_aestronglyMeasurable (g:=K) hx (hF.prodMk hv.aestronglyMeasurable)
  filter_upwards [hb] with u hu
  refine ((acts (F u)).le_opNorm (v u)).trans ?_
  simpa only [acts,Matrix.l2_opNorm_toEuclideanCLM] using
    mul_le_mul_of_nonneg_right hu (norm_nonneg (v u))

theorem orbit_projected_error (hw : Integrable w (city N)) (hv : Integrable v (city N))
    (hF : AEStronglyMeasurable F (city N)) (hb : ∀ᵐ u ∂city N, ‖F u‖ ≤ b) :
    ‖orbitValue w / orbitValue v - retainedRatio v F‖ ≤
      orbitNorm (fun u => w u - acts (F u) (v u)) / ‖orbitValue v‖ := by
  have hdiff : orbitValue w - orbitValue (fun u => acts (F u) (v u)) =
      orbitValue (fun u => w u - acts (F u) (v u)) := by
    have hc : Integrable (fun u => beamZ N (w u)) (city N) :=
      (contraction N).integrable_comp hw
    have hd : Integrable (fun u => beamZ N (acts (F u) (v u))) (city N) :=
      (contraction N).integrable_comp (retained_integrable hv hF hb)
    unfold orbitValue
    rw [← integral_sub hc hd]
    exact integral_congr_ae (ae_of_all _ fun u => (inner_sub_right _ _ _).symm)
  rw [retainedRatio,← sub_div,hdiff,norm_div]
  exact div_le_div_of_nonneg_right (orbitNorm_value _) (norm_nonneg _)

/-- The parameter `α` can be the per-site charge times the number of sites,
and `c` the extracted vacuum term. -/
theorem orbit_projected_compensated (hw : Integrable w (city N)) (hv : Integrable v (city N))
    (hF : AEStronglyMeasurable F (city N)) (hb : ∀ᵐ u ∂city N, ‖F u‖ ≤ b)
    {α : ℝ} {c : ℂ} (hl : Real.exp (-α) ≤ ‖Complex.exp (-c) * orbitValue v‖) :
    ‖orbitValue w / orbitValue v - retainedRatio v F‖ ≤
      Real.exp (α - c.re) * orbitNorm (fun u => w u - acts (F u) (v u)) := by
  rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← one_div,
      div_le_iff₀ (Real.exp_pos _), mul_right_comm, ← Real.exp_add, neg_add_eq_sub] at hl
  have hp : 0 < ‖orbitValue v‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (Real.exp_pos _).le
  refine (orbit_projected_error hw hv hF hb).trans ?_
  rw [div_le_iff₀ hp, mul_comm (Real.exp _), mul_assoc]
  exact le_mul_of_one_le_right (integral_nonneg fun _ => norm_nonneg _) hl

open scoped ComplexOrder

/-- A relative bound on the projected residual costs no extra factor of volume.
It also controls the zero-density set. -/
theorem orbit_projected_relative (hw : Integrable w (city N)) (hv : Integrable v (city N))
    (hF : AEStronglyMeasurable F (city N)) (hb : ∀ᵐ u ∂city N, ‖F u‖ ≤ b)
    (hz : orbitValue v ≠ 0) (hp : ∀ᵐ u ∂city N, 0 ≤ beamZ N (v u))
    {ε : ℝ} (he : 0 ≤ ε) (hr : ∀ᵐ u ∂city N,
      ‖beamZ N (w u - acts (F u) (v u))‖ ≤ ε * ‖beamZ N (v u)‖) :
    ‖orbitValue w / orbitValue v - retainedRatio v F‖ ≤ ε := by
  have h1 : Integrable (fun u => beamZ N (v u)) (city N) :=
    (contraction N).integrable_comp hv
  have h2 : Integrable (fun u => beamZ N (w u - acts (F u) (v u))) (city N) :=
    (contraction N).integrable_comp (hw.sub (retained_integrable hv hF hb))
  have ht : (∫ u, ‖beamZ N (v u)‖ ∂city N) = (orbitValue v).re := by
    refine Eq.trans ?_ (integral_re h1)
    apply integral_congr_ae
    filter_upwards [hp] with u hu using (Complex.re_eq_norm.mpr hu).symm
  refine (orbit_projected_error hw hv hF hb).trans ((div_le_iff₀ (norm_pos_iff.mpr hz)).mpr ?_)
  refine (integral_mono_ae h2.norm (h1.norm.const_mul ε) hr).trans ?_
  rw [integral_const_mul, ht]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) he

private theorem vector_int {f : OrbitVector N} (hf : RG.Envelope f) :
    Integrable f (city N) := by
  obtain ⟨C,hC⟩ := hf.cost
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (ae_of_all _ hC)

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
    (hn : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitNorm (step i W) ≤ orbitNorm W)
    (v : ∀ i, OrbitVector (mid (a i) B))
    (h : ∀ i < k, ∀ u w, u =ᵐ[city _] w → step i u =ᵐ[city _] step i w)
    (h0 : ∀ u, v k u = bareVector P clip β q.threshold u.1)
    (htower : ∀ i < k, v i =ᵐ[city _] step i (v (i+1)))
    {i : ℕ} (hi : i ≤ k)

include hr ht hu he hs hf v h h0 htower hi

theorem orbit_level_integrable : Integrable (v i) (city _) := by
  have h1 := (orbit_marked P a step clip β q k hr ht hu he hs hf hi (tame_const 1)).1
  exact (vector_int h1).congr (downMark_agrees P a step clip β q k v h h0 htower hi)

variable {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)}
    (ho : Tame O) {F : Orbit (mid (a i) B) → FC (Single (mid (a i) B))}
    (hF : AEStronglyMeasurable F (city _)) {b : ℝ} (hb : ∀ᵐ u ∂city _, ‖F u‖ ≤ b)
include ho hF hb

theorem orbit_expectation_retained :
    ‖expectation 0 (actionCutoff q.threshold β (flowAction clip)) O - retainedRatio (v i) F‖ ≤
      orbitNorm (fun u => downMark P a step clip β q k i O u - acts (F u) (v i u)) /
        ‖orbitValue (v i)‖ := by
  rw [← orbit_expectation P a step clip β q k hr ht hu he hs hf v h h0 htower hi ho]
  exact orbit_projected_error
    (vector_int (orbit_marked P a step clip β q k hr ht hu he hs hf hi ho).1)
    (orbit_level_integrable P a step clip β q k hr ht hu he hs hf v h h0 htower hi) hF hb

theorem orbit_expectation_compensated {α : ℝ} {c : ℂ}
    (hl : Real.exp (-α) ≤ ‖Complex.exp (-c) * orbitValue (v i)‖) :
    ‖expectation 0 (actionCutoff q.threshold β (flowAction clip)) O - retainedRatio (v i) F‖ ≤
      Real.exp (α - c.re) *
        orbitNorm (fun u => downMark P a step clip β q k i O u - acts (F u) (v i u)) := by
  rw [← orbit_expectation P a step clip β q k hr ht hu he hs hf v h h0 htower hi ho]
  exact orbit_projected_compensated
    (vector_int (orbit_marked P a step clip β q k hr ht hu he hs hf hi ho).1)
    (orbit_level_integrable P a step clip β q k hr ht hu he hs hf v h h0 htower hi) hF hb hl

include hn in
theorem orbit_expectation_relative {ε : ℝ} (hε : 0 ≤ ε)
    (hres : ∀ᵐ u ∂city _,
      ‖beamZ _ (downMark P a step clip β q k i O u - acts (F u) (v i u))‖ ≤
        ε * ‖beamZ _ (v i u)‖) :
    ‖expectation 0 (actionCutoff q.threshold β (flowAction clip)) O - retainedRatio (v i) F‖ ≤ ε := by
  rw [← orbit_expectation P a step clip β q k hr ht hu he hs hf v h h0 htower hi ho]
  exact orbit_projected_relative
    (vector_int (orbit_marked P a step clip β q k hr ht hu he hs hf hi ho).1)
    (orbit_level_integrable P a step clip β q k hr ht hu he hs hf v h h0 htower hi) hF hb
    (orbit_partition P a step clip β q k hr ht hu he hs hf v h h0 htower hi).1
    (orbit_partition_positive P a step clip β q k hr ht hu he hs hf hn v h h0 htower hi) hε hres

end
end Paper.Occupied
