import ConnectedSourceLimits

/-! Ordinary Riemann quadrature on the actual half-open four-dimensional
microscopic cell partition: the upper face has measure zero, every residue
cell has volume a^4, and sample-to-profile error is controlled by uniform
continuity on the closed cell. No quadrature-convergence premise. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.TranslationAverage Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal

def openCell (a0 : ℝ) : Set Coordinates := Set.univ.pi (fun _ => Set.Ico (0:ℝ) a0)

def gridUpper (a : ℝ) (M : ℕ+) (r : Residues M) : Coordinates := fun μ => a*((r μ).val+1)

def gridBox (a : ℝ) (M : ℕ+) (r : Residues M) : Set Coordinates :=
  Set.univ.pi (fun μ => Set.Ico (gridPoint a M r μ) (gridUpper a M r μ))

lemma gridUpper_diff (a : ℝ) (M : ℕ+) (r : Residues M) (μ : Fin 4) :
    gridUpper a M r μ - gridPoint a M r μ = a := by
  unfold gridUpper gridPoint
  ring

theorem gridBox_measurable (a : ℝ) (M : ℕ+) (r : Residues M) : MeasurableSet (gridBox a M r) := by
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

theorem openCell_subset_cell (a0 : ℝ) : openCell a0 ⊆ cell a0 := by
  intro x hx
  change ∀ μ ∈ (Set.univ : Set (Fin 4)),x μ ∈ Set.Ico (0:ℝ) a0 at hx
  exact ⟨fun μ => (hx μ trivial).1,fun μ => (hx μ trivial).2.le⟩

theorem gridBox_subset_openCell (a a0 : ℝ) (M : ℕ+) (r : Residues M)
    (ha : 0<a) (hmesh : a*(M.val:ℝ)=a0) : gridBox a M r ⊆ openCell a0 := by
  intro x hx μ hm
  have hxμ := hx μ hm
  change gridPoint a M r μ ≤ x μ ∧ x μ < gridUpper a M r μ at hxμ
  have hg : 0 ≤ gridPoint a M r μ := by unfold gridPoint; positivity
  have hu : gridUpper a M r μ ≤ a0 := by
    unfold gridUpper
    have hv : (((r μ).val:ℝ)+1) ≤ M.val := by exact_mod_cast (r μ).val_lt
    exact (mul_le_mul_of_nonneg_left hv ha.le).trans (le_of_eq hmesh)
  exact ⟨hg.trans hxμ.1,hxμ.2.trans_le hu⟩

/-- Distinct physical residue boxes are disjoint, with the upper endpoint
excluded in EACH coordinate. -/
theorem gridBox_disjoint (a : ℝ) (M : ℕ+) (ha : 0<a) {r s : Residues M} (hrs : r≠s) :
    Disjoint (gridBox a M r) (gridBox a M s) := by
  obtain ⟨μ,hμ⟩ : ∃ μ,r μ≠s μ := by by_contra! hh; exact hrs (funext hh)
  have hval : (r μ).val ≠ (s μ).val := fun h => hμ (ZMod.val_injective M.val h)
  apply Set.disjoint_left.mpr
  intro x hr hs
  have h1 := hr μ trivial
  have h2 := hs μ trivial
  change a*((r μ).val:ℝ) ≤ x μ ∧ x μ < a*((r μ).val+1) at h1
  change a*((s μ).val:ℝ) ≤ x μ ∧ x μ < a*((s μ).val+1) at h2
  rcases lt_or_gt_of_ne hval with h|h
  · have hcast : ((r μ).val:ℝ)+1 ≤ (s μ).val := by exact_mod_cast h
    have hle := mul_le_mul_of_nonneg_left hcast ha.le
    linarith [h1.2,h2.1]
  · have hcast : ((s μ).val:ℝ)+1 ≤ (r μ).val := by exact_mod_cast h
    have hle := mul_le_mul_of_nonneg_left hcast ha.le
    linarith [h2.2,h1.1]

/-- The offset coordinate floor designates exactly one physical residue at
each point of the half-open coarse cell. -/
theorem gridBox_cover (a a0 : ℝ) (M : ℕ+) (ha : 0<a) (hmesh : a*(M.val:ℝ)=a0) :
    (⋃ r : Residues M, gridBox a M r) = openCell a0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hx
    exact gridBox_subset_openCell a a0 M r ha hmesh hr
  · intro hx
    let k (μ : Fin 4) : ℕ := (⌊x μ/a⌋ : ℤ).toNat
    have hk0 (μ : Fin 4) : 0 ≤ (⌊x μ/a⌋ : ℤ) := Int.floor_nonneg.mpr
      (div_nonneg (hx μ trivial).1 ha.le)
    have hkcast (μ : Fin 4) : (k μ:ℝ) = (⌊x μ/a⌋ : ℤ) := by
      unfold k
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (hk0 μ)]
    have hkM (μ : Fin 4) : k μ < M.val := by
      have hq : x μ/a < (M.val:ℝ) := (div_lt_iff₀ ha).2 (by rw [mul_comm, hmesh]; exact (hx μ trivial).2)
      have h : (k μ:ℝ) < M.val := by rw [hkcast]; exact (Int.floor_le _).trans_lt hq
      exact_mod_cast h
    let r : Residues M := fun μ => (k μ : ZMod M.val)
    have hr (μ : Fin 4) : (r μ).val=k μ := ZMod.val_natCast_of_lt (hkM μ)
    apply Set.mem_iUnion.mpr ⟨r,?_⟩
    intro μ hm
    change a*((r μ).val:ℝ) ≤ x μ ∧ x μ < a*((r μ).val+1)
    rw [hr,hkcast]
    constructor
    · have h := (le_div_iff₀ ha).1 (Int.floor_le (x μ/a))
      simpa only [mul_comm] using h
    · have h := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one (x μ/a))
      simpa only [mul_comm] using h

/-- Actual cell volume and sample distance. -/
theorem gridBox_realVolume (a : ℝ) (M : ℕ+) (r : Residues M) (ha : 0<a) :
    (volume (gridBox a M r)).toReal = a^4 := by
  unfold gridBox
  rw [Real.volume_pi_Ico_toReal (fun μ => le_of_sub_nonneg (by rw [gridUpper_diff]; exact ha.le))]
  simp [gridUpper_diff]

theorem gridBox_dist (a : ℝ) (M : ℕ+) (r : Residues M) (ha : 0<a)
    (x : Coordinates) (hx : x∈gridBox a M r) : dist x (gridPoint a M r)<a := by
  rw [dist_pi_lt_iff ha]
  intro μ
  have h := hx μ trivial
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2,gridUpper_diff a M r μ]

/-- The physical coarse cell and half-open coarse cell agree up to volume
zero: no lost or duplicate positive-volume boundary mass. -/
theorem openCell_ae_cell (a0 : ℝ) : openCell a0 =ᵐ[(volume : Measure Coordinates)] cell a0 :=
  Measure.univ_pi_Ico_ae_eq_Icc

#print axioms gridBox_cover
#print axioms gridBox_disjoint
#print axioms gridBox_realVolume
#print axioms gridBox_dist
#print axioms openCell_ae_cell

/-- Partition the integral into the actual finitely many microscopic boxes. -/
theorem gridBox_integral_partition (a a0 : ℝ) (M : ℕ+) (f : Coordinates → ℂ)
    (ha : 0<a) (hmesh : a*(M.val:ℝ)=a0) (hf : IntegrableOn f (cell a0)) :
    (∫ x in cell a0,f x ∂volume) = ∑ r : Residues M, ∫ x in gridBox a M r,f x ∂volume := by
  rw [← setIntegral_congr_set (openCell_ae_cell a0)]
  have he : (⋃ r ∈ (Finset.univ : Finset (Residues M)), gridBox a M r) = openCell a0 := by
    simp [gridBox_cover a a0 M ha hmesh]
  rw [← he]
  apply integral_biUnion_finset
  · exact fun r _ => gridBox_measurable a M r
  · intro r hr s hs hrs
    exact gridBox_disjoint a M ha hrs
  · intro r hr
    exact hf.mono_set ((gridBox_subset_openCell a a0 M r ha hmesh).trans (openCell_subset_cell a0))

/-- Integral of the constant lower-corner sample on one verified box. -/
theorem gridBox_integral_const (a : ℝ) (M : ℕ+) (r : Residues M) (ha : 0<a) (z : ℂ) :
    (∫ _x in gridBox a M r,z ∂volume) = (a:ℂ)^4*z := by
  rw [setIntegral_const,measureReal_def,gridBox_realVolume a M r ha,Complex.real_smul,Complex.ofReal_pow]

/-- Sample error on one box is paid by its actual volume a^4. -/
theorem gridBox_sample_error (a a0 : ℝ) (M : ℕ+) (r : Residues M) (f : Coordinates → ℂ)
    (ha : 0<a) (hmesh : a*(M.val:ℝ)=a0) (hf : IntegrableOn f (cell a0)) (ε : ℝ)
    (herr : ∀ x∈gridBox a M r, ‖f x-f (gridPoint a M r)‖≤ε) :
    ‖(∫ x in gridBox a M r,f x ∂volume)-(a:ℂ)^4*f (gridPoint a M r)‖ ≤ ε*a^4 := by
  have hs := (gridBox_subset_openCell a a0 M r ha hmesh).trans (openCell_subset_cell a0)
  have hfbox := hf.mono_set hs
  have hvol : volume (gridBox a M r)<⊤ := (measure_mono hs).trans_lt (cell_compact a0).measure_lt_top
  have hc : IntegrableOn (fun _ : Coordinates => f (gridPoint a M r)) (gridBox a M r) :=
    integrableOn_const hvol.ne
  rw [← gridBox_integral_const a M r ha,← integral_sub hfbox hc]
  have he := norm_setIntegral_le_of_norm_le_const hvol herr
  rwa [measureReal_def,gridBox_realVolume a M r ha] at he

/-- Normalize the discrete samples using the exact equality a0=a*M and
actual box volume. -/
theorem gridAverage_as_box_samples (a a0 : ℝ) (M : ℕ+) (f : Coordinates → ℂ)
    (ha : 0<a) (hmesh : a*(M.val:ℝ)=a0) :
    gridAverage a M f = ((a0:ℂ)^4)⁻¹ * ∑ r : Residues M, (a:ℂ)^4*f (gridPoint a M r) := by
  unfold gridAverage
  rw [← Finset.mul_sum, ← mul_assoc]
  have hc : (a0:ℂ)=(a:ℂ)*(M.val:ℂ) := by exact_mod_cast hmesh.symm
  have hna : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hnm : (M.val:ℂ)≠0 := Nat.cast_ne_zero.mpr M.pos.ne'
  rw [hc,mul_pow,mul_inv]
  congr 1
  field_simp

/-- Exact normalized quadrature error bound (one, not a growing grid-cardinal
factor). This is the pure-analysis supplier previously left open. -/
theorem gridAverage_quadrature_error (a a0 : ℝ) (M : ℕ+) (f : Coordinates → ℂ)
    (ha : 0<a) (ha0 : 0<a0) (hmesh : a*(M.val:ℝ)=a0) (hf : IntegrableOn f (cell a0))
    (ε : ℝ) (herr : ∀ r : Residues M,∀ x∈gridBox a M r, ‖f x-f (gridPoint a M r)‖≤ε) :
    ‖gridAverage a M f-cellAverage a0 f‖≤ε := by
  rw [gridAverage_as_box_samples a a0 M f ha hmesh]
  unfold cellAverage
  rw [gridBox_integral_partition a a0 M f ha hmesh hf,← mul_sub,← Finset.sum_sub_distrib,
    norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha0.le]
  have hn : a0≠0 := ha0.ne'
  calc
    _ ≤ (a0^4)⁻¹ * ∑ r : Residues M, ‖(a:ℂ)^4*f (gridPoint a M r)-∫ x in gridBox a M r,f x ∂volume‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (a0^4)⁻¹ * ∑ _r : Residues M, ε*a^4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_sub_rev]
      exact gridBox_sample_error a a0 M r f ha hmesh hf ε (herr r)
    _ = ε := by
      rw [Finset.sum_const,Finset.card_univ,residue_card,nsmul_eq_mul,Nat.cast_pow]
      have he : ((M.val:ℝ)^4) * (ε*a^4) = a0^4*ε := by rw [← hmesh]; ring
      rw [he,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

/-- Literal residue-grid Riemann convergence for every continuous coefficient
on the actual closed cell as its microscopic mesh tends to zero. -/
theorem gridAverage_riemann (a0 : ℝ) (ha0 : 0<a0) (a : ℕ → ℝ) (M : ℕ → ℕ+)
    (hmesh : ∀ᶠ n in atTop,0<a n ∧ a n*((M n).val:ℝ)=a0)
    (ha : Tendsto a atTop (𝓝 0)) (f : Coordinates → ℂ) (hf : ContinuousOn f (cell a0)) :
    Tendsto (fun n => gridAverage (a n) (M n) f) atTop (𝓝 (cellAverage a0 f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have huc := Metric.uniformContinuousOn_iff.mp ((cell_compact a0).uniformContinuousOn_of_continuous hf)
  obtain ⟨δ,hδ,hm⟩ := huc (ε/2) (by positivity)
  have hint : IntegrableOn f (cell a0) (volume : Measure Coordinates) := hf.integrableOn_compact (cell_compact a0)
  filter_upwards [hmesh,ha.eventually (gt_mem_nhds hδ)] with n hn hd
  rw [dist_eq_norm]
  have herr (r : Residues (M n)) (x : Coordinates) (hx : x∈gridBox (a n) (M n) r) :
      ‖f x-f (gridPoint (a n) (M n) r)‖≤ε/2 := by
    have hxc := openCell_subset_cell a0 (gridBox_subset_openCell (a n) a0 (M n) r hn.1 hn.2 hx)
    have hrc := gridPoint_mem (a n) a0 (M n) r hn.1 hn.2
    have hdist := (gridBox_dist (a n) (M n) r hn.1 x hx).trans hd
    simpa only [dist_eq_norm] using (hm x hxc _ hrc hdist).le
  exact (gridAverage_quadrature_error (a n) a0 (M n) f hn.1 ha0 hn.2 hint _ herr).trans_lt (by linarith)

#print axioms gridBox_integral_partition
#print axioms gridBox_sample_error
#print axioms gridAverage_as_box_samples
#print axioms gridAverage_quadrature_error
#print axioms gridAverage_riemann
end Step17Prep.Log
