import OrbitRetained

/-! # Scalar insertions at the observing scale

The projected vacuum gives an exact bound for scalar marks. Pulling a
scalar mark through a forest average uses just the gauge kernel. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

section Scalar
variable {N : Side} (v : OrbitVector N) (g : Orbit N → ℂ)

theorem orbit_scalar_eq_retained :
    ((∫ u, g u * beamZ N (v u) ∂city N) / orbitValue v) =
      retainedRatio v (fun u => g u • (1 : FC (Single N))) := by
  unfold retainedRatio orbitValue
  simp only [act_smul,YM.CF.act_one,beamZ,inner_smul_right]

theorem orbit_scalar_le (hv : Integrable v (city N)) (hp : ∀ᵐ u ∂city N, 0 ≤ beamZ N (v u))
    (hg : Measurable g) {b : ℝ} (hb : ∀ u, ‖g u‖ ≤ b) :
    ‖(∫ u, g u * beamZ N (v u) ∂city N) / orbitValue v‖ ≤ b := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb (1, Classical.arbitrary _))
  by_cases hz : orbitValue v = 0
  · rw [hz, div_zero, norm_zero]; exact hb0
  have h1 : Integrable (fun u => beamZ N (v u)) (city N) :=
    (contraction N).integrable_comp hv
  have ht : (∫ u, ‖beamZ N (v u)‖ ∂city N) = (orbitValue v).re := by
    refine Eq.trans ?_ (integral_re h1)
    apply integral_congr_ae
    filter_upwards [hp] with u hu using (Complex.re_eq_norm.mpr hu).symm
  have h2 := h1.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hb)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono h2.norm (h1.norm.const_mul b) ?_).trans ?_
  · intro u
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _)
  · rw [integral_const_mul, ht]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb0

theorem retained_scalar_le (hv : Integrable v (city N)) (hp : ∀ᵐ u ∂city N, 0 ≤ beamZ N (v u))
    (hg : Measurable g) {b : ℝ} (hb : ∀ u, ‖g u‖ ≤ b) :
    ‖retainedRatio v (fun u => g u • (1 : FC (Single N)))‖ ≤ b :=
  (orbit_scalar_eq_retained v g) ▸ orbit_scalar_le v g hv hp hg hb

end Scalar

section Pull
variable {N M : Side} (T : RG.StepData (More N) (More M)) (β : ℝ) (g : Orbit N → ℂ)

/-- The next finer scalar depends only on the fine gauge configuration. -/
def scalarPull (u : Orbit M) : ℂ := ∫ s : Orbit N, T.density β u.1 s.1 • g s ∂city N

private theorem scalar_kernel_meas {A B S T : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace T]
    {p : A × B → ℝ} (hp : Measurable p) {f : B × T → ℂ} (hf : Measurable f)
    (μ : Measure (B × T)) [SFinite μ] :
    Measurable (fun u : A × S => ∫ s, p (u.1,s.1) • f s ∂μ) := by
  have hd : Measurable (fun z : (A × S) × (B × T) => p (z.1.1,z.2.1)) :=
    hp.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  exact ((hd.smul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable

theorem scalarPull_measurable (hp : T.IsKernel β SU.group) (hg : Measurable g) :
    Measurable (scalarPull T β g) :=
  scalar_kernel_meas (S:=Ids M) (T:=Ids N) hp.meas hg (city N)

theorem scalarPull_le (hp : T.IsKernel β SU.group) {b : ℝ} (hb : ∀ s, ‖g s‖ ≤ b) (u : Orbit M) :
    ‖scalarPull T β g u‖ ≤ b := by
  have hi : Integrable (fun s : Orbit N => T.density β u.1 s.1) (city N) :=
    (hp.integrable u.1).comp_fst _
  have ht : (∫ s : Orbit N, T.density β u.1 s.1 ∂city N) = 1 := by
    rw [city,integral_prod _ hi]
    simp only [integral_const,probReal_univ,one_smul,hp.total]
  refine (norm_integral_le_of_norm_le (hi.mul_const b) ?_).trans ?_
  · exact ae_of_all _ fun s => by
      rw [norm_smul,Real.norm_of_nonneg (hp.positive _ _)]
      exact mul_le_mul_of_nonneg_left (hb s) (hp.positive _ _)
  · rw [integral_mul_const,ht,one_mul]


theorem scalarPull_read (hg : Measurable g) {b : ℝ} (hb : ∀ s, ‖g s‖ ≤ b)
    (v : OrbitVector M) (W : Orbit N → Orbit M → Phys N)
    (hf : Integrable (fun z : Orbit N × Orbit M => W z.1 z.2) ((city N).prod (city M)))
    (hc : ∀ s u, beamZ N (W s u) = T.density β u.1 s.1 • beamZ M (v u)) :
    (∫ s, g s * beamZ N (∫ u, W s u ∂city M) ∂city N) =
      ∫ u, scalarPull T β g u * beamZ M (v u) ∂city M := by
  let L := fun z : Orbit N × Orbit M => g z.1 * beamZ N (W z.1 z.2)
  have h1 : Integrable (fun z : Orbit N × Orbit M => beamZ N (W z.1 z.2))
      ((city N).prod (city M)) := (contraction N).integrable_comp hf
  have hi : Integrable L ((city N).prod (city M)) :=
    h1.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => hb z.1)
  calc
    _ = ∫ s, (∫ u, L (s,u) ∂city M) ∂city N := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with s hs
      change g s * contraction N (∫ u, W s u ∂city M) =
        ∫ u, g s * contraction N (W s u) ∂city M
      rw [integral_const_mul,(contraction N).integral_comp_comm hs]
    _ = ∫ u, (∫ s, L (s,u) ∂city N) ∂city M :=
      (integral_prod L hi).symm.trans (integral_prod_symm L hi)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      change (∫ s, L (s,u) ∂city N) = scalarPull T β g u * beamZ M (v u)
      rw [scalarPull,← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [L]
      rw [hc,mul_smul_comm,smul_mul_assoc]

end Pull

variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (v : Orbit (mid b B) → Phys (mid b B))

variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ) (hp : T.IsKernel β SU.group)

include h k g he hd hp in
theorem forest_scalar_retained (f : Orbit (mid a B) → ℂ) (hm : Measurable f)
    {c : ℝ} (hb : ∀ s, ‖f s‖ ≤ c)
    (hf : Integrable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2)
      ((city (mid a B)).prod (city (mid b B)))) :
    retainedRatio (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B))
        (fun s => f s • (1 : FC (Single (mid a B)))) =
      retainedRatio v (fun u => scalarPull T β f u • (1 : FC (Single (mid b B)))) := by
  rw [← orbit_scalar_eq_retained,← orbit_scalar_eq_retained,
    scalarPull_read T β f hm hb v (forestTransfer G T A D q d Q β M v j) hf
      (forest_conditional P G T A D q d Q β M v h k g he hd)]
  unfold orbitValue
  rw [forest_vector P G T A D q d Q β M v h k g he hd hp hf]

end
end Paper.Occupied
