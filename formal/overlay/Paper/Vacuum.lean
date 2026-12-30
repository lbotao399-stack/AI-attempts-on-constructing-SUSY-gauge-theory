import Mathlib

/-! # Two vacuum estimates

Step 5 removes the vacuum constants separately. In Step 30 the energy in
a fixed volume can have either sign. Only the negative part enters the
recursion. These implications do not assume that the lattice flow supplies
their premises. -/

namespace Paper.Vacuum
open MeasureTheory Filter
open scoped Topology

/-- Subtract two compensated densities after division by their integrated
vacuum coefficients. The same estimate holds for the supremum norm. -/
theorem divide {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d d' : ℝ} (f f' : F) (hd : 0 < d)
    (h : |d' - d| ≤ ‖f' - f‖) (small : |d' - d| ≤ d/2) :
    d/2 ≤ d' ∧ ‖d'⁻¹ • f' - d⁻¹ • f‖ ≤ 2/d * ‖f' - f‖ * (1 + ‖f‖/d) := by
  have lo : d/2 ≤ d' := by linarith [(abs_le.mp small).1]
  have hd' : 0 < d' := by linarith
  refine ⟨lo,?_⟩
  have e : d'⁻¹ • f' - d⁻¹ • f = d'⁻¹ • ((f' - f) - ((d' - d)/d) • f) := by
    apply (smul_right_injective _ hd'.ne') -- cancel the second denominator
    dsimp only
    rw [smul_sub,smul_inv_smul₀ hd'.ne',smul_smul,smul_inv_smul₀ hd'.ne',
      sub_div,div_self hd.ne',sub_smul,one_smul,div_eq_mul_inv]
    abel
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd')]
  calc
    _ ≤ (2/d) * (‖f' - f‖ + ‖((d' - d)/d) • f‖) := by
      have h' : d'⁻¹ ≤ 2/d := by
        rw [inv_eq_one_div]
        exact (div_le_div_iff₀ hd' hd).mpr (by linarith)
      exact mul_le_mul h' (norm_sub_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ (2/d) * (‖f' - f‖ + ‖f' - f‖/d * ‖f‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hd]
      gcongr
    _ = _ := by ring

/-- The volume recursion with any positive integer lag. The forcing may
have either sign. A single bound works for all residue classes. -/
theorem recursion {U E : ℕ → ℝ} {k : ℕ} {r C : ℝ} (hk : 0 < k)
    (hr : 0 ≤ r) (hlt : r < 1) (hu : ∀ i, 0 ≤ U i)
    (step : ∀ i, U (i+k) ≤ r * (U i + C * E i)) (he : Tendsto E atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have forcing : Tendsto (fun i => r * (C * E i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he.const_mul C).const_mul r
  obtain ⟨i,hi⟩ := eventually_atTop.mp (forcing.eventually
    (gt_mem_nhds (show (0:ℝ) < (1-r)*(ε/2) by positivity)))
  let M := ∑ j ∈ Finset.range k, U (i+j)
  have bound (j : ℕ) (hj : j < k) (n : ℕ) : U (i+j+n*k) ≤ r^n * M + ε/2 := by
    induction n with
    | zero =>
      rw [zero_mul,add_zero,pow_zero,one_mul]
      exact le_add_of_le_of_nonneg
        (Finset.single_le_sum (f:=fun j => U (i+j)) (fun j _ => hu _) (Finset.mem_range.mpr hj))
        (by positivity)
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,pow_succ]
      refine (step _).trans ?_
      have h1 := mul_le_mul_of_nonneg_left ih hr
      have h2 := hi (i+j+n*k) (by omega)
      linarith
  have tail : Tendsto (fun n : ℕ => r^n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).mul_const M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tail.eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))
  refine ⟨i+N*k,fun t ht => ?_⟩
  have a := bound ((t-i)%k) (Nat.mod_lt _ hk) ((t-i)/k)
  have b := hN ((t-i)/k) ((Nat.le_div_iff_mul_le hk).mpr (by omega))
  rw [Nat.mul_comm _ k, Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega : i ≤ t)] at a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hu t)]
  linarith

open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrate the two signs separately, using the endpoint bound for the signed integral. -/
theorem energy_bound {e κ : X → ℝ} {a b U E : ℝ} (hb : 0 ≤ b)
    (hk : ∀ᵐ x ∂μ, a ≤ κ x ∧ κ x ≤ b) (he : Integrable e μ)
    (hw : Integrable (fun x => κ x * e x) μ)
    (hend : (∫ x, κ x * e x ∂μ) ≤ U) (hneg : (∫ x, max (-e x) 0 ∂μ) ≤ E) :
    a * (∫ x, |e x| ∂μ) ≤ U + 2*b*E := by
  have p : ∀ᵐ x ∂μ, a * |e x| ≤ κ x * e x + 2*b*max (-e x) 0 := by
    filter_upwards [hk] with x hx
    rcases le_total 0 (e x) with h | h
    · rw [abs_of_nonneg h,max_eq_right (by linarith : -e x ≤ 0),mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right hx.1 h
    · rw [abs_of_nonpos h,max_eq_left (by linarith : 0 ≤ -e x)]
      linarith [mul_le_mul_of_nonneg_right (hx.1.trans hx.2) (neg_nonneg.mpr h),
        mul_le_mul_of_nonneg_right hx.2 (neg_nonneg.mpr h)]
  have q := integral_mono_ae (he.abs.const_mul a) (hw.add (he.neg_part.const_mul (2*b))) p
  simp only [Pi.add_apply] at q
  rw [integral_const_mul,integral_add hw (he.neg_part.const_mul (2*b)),integral_const_mul] at q
  exact q.trans (add_le_add hend (mul_le_mul_of_nonneg_left hneg (by positivity)))

/-- A common sequence with small energy, then a possibly coupling-dependent
subsequence of bounded deficit. Infinite deficits on null sets are allowed.
Only the uniform first moment of the deficit is needed. -/
theorem select {e : ℕ → X → ℝ} {H : ℕ → X → ℝ≥0∞} {M : ℝ≥0∞}
    (he : ∀ i, Integrable (e i) μ)
    (h : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0))
    (hH : ∀ i, Measurable (H i)) (hM : M < ∞) (hm : ∀ i, (∫⁻ x, H i x ∂μ) ≤ M) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => e (ns i) x) atTop (𝓝 0) ∧
      ∃ (φ : ℕ → ℕ) (m : ℕ), StrictMono φ ∧ (∀ i, H (ns (φ i)) x < m) ∧
        Tendsto (fun i => e (ns (φ i)) x) atTop (𝓝 0) := by
  have t : TendstoInMeasure μ e atTop (0 : X → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
      (fun i => (he i).aestronglyMeasurable) aestronglyMeasurable_zero
    simp only [sub_zero,eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (he _),Real.norm_eq_abs]
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
  obtain ⟨ns,hs,ht⟩ := t.exists_seq_tendsto_ae
  have mf := fun i => hH (ns i)
  have bnd : (∫⁻ x, liminf (fun i => H (ns i) x) atTop ∂μ) < ∞ := by
    refine lt_of_le_of_lt ((lintegral_liminf_le mf).trans ?_) hM
    exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun i => hm _))
  refine ⟨ns,hs,?_⟩
  filter_upwards [ht,ae_lt_top (Measurable.liminf mf) bnd.ne] with x tx hx
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hx.ne
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h:=hm))
  exact ⟨tx,φ,m,hφ,hf,tx.comp hφ.tendsto_atTop⟩


/-- Uniform integrability of the negative part needs only a first moment
for the deficit, a second moment for the energy and the sign on bounded
deficits. The second index runs over shifted cutoff subsequences. -/
theorem negative [IsFiniteMeasure μ] {H e : ℕ → ℕ → X → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (he : ∀ i l, Integrable (e i l) μ)
    (he2 : ∀ i l, Integrable (fun x => e i l x ^ 2) μ)
    (hH : ∀ i l, Integrable (H i l) μ) (hp : ∀ i l, ∀ᵐ x ∂μ, 0 ≤ H i l x)
    (hs : ∀ i l, (∫ x, e i l x ^ 2 ∂μ) ≤ M) (hm : ∀ i l, (∫ x, H i l x ∂μ) ≤ M)
    (sign : ∀ η : ℝ, 0 < η → ∀ t : ℝ,
      ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, H i l x ≤ t → -e i l x ≤ η) :
    (∀ i l, (∫ x, max (-e i l x) 0 ∂μ) ≤ ⨆ j, ∫ x, max (-e i j x) 0 ∂μ) ∧
    Tendsto (fun i => ⨆ l, ∫ x, max (-e i l x) 0 ∂μ) atTop (𝓝 0) := by
  have major (i l : ℕ) : (∫ x, max (-e i l x) 0 ∂μ) ≤ μ.real Set.univ + M := by
    have p := integral_mono (he i l).neg_part
      ((integrable_const (1:ℝ)).add (he2 i l)) (fun x => by
        change max (-e i l x) 0 ≤ 1 + e i l x ^ 2
        exact max_le (by nlinarith [sq_nonneg (e i l x + 1/2)]) (by positivity))
    simp only [Pi.add_apply,integral_add (integrable_const _) (he2 i l),integral_const,
      smul_eq_mul,mul_one] at p
    exact p.trans (add_le_add le_rfl (hs i l))
  have le (i l : ℕ) : (∫ x, max (-e i l x) 0 ∂μ) ≤ ⨆ j, ∫ x, max (-e i j x) 0 ∂μ := by
    apply le_ciSup _ l
    exact ⟨μ.real Set.univ + M,by rintro _ ⟨j,rfl⟩; exact major i j⟩
  refine ⟨le,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hm0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  let η := ε/(μ.real Set.univ + M + M + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨I,hI⟩ := eventually_atTop.mp (sign η hη (1/η^2))
  refine ⟨I,fun i hi => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    ((integral_nonneg (fun x => le_max_right (-e i 0 x) 0)).trans (le i 0))]
  refine lt_of_le_of_lt (ciSup_le (fun l => ?_))
    (show η * (μ.real Set.univ + M + M) < ε by
      have eq : η * (μ.real Set.univ + M + M + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith)
  have p : ∀ᵐ x ∂μ, max (-e i l x) 0 ≤ η * (1 + e i l x ^ 2 + H i l x) := by
    filter_upwards [hp i l,hI i hi l] with x hx small
    refine max_le ?_ (by positivity)
    by_cases ht : H i l x ≤ 1/η^2
    · exact (small ht).trans (le_mul_of_one_le_right hη.le (by nlinarith))
    · have large := (div_lt_iff₀ (by positivity : 0 < η^2)).mp (not_le.mp ht)
      apply le_of_mul_le_mul_left _ hη
      nlinarith [sq_nonneg (η * e i l x + 1/2),sq_nonneg η]
  have q := integral_mono_ae (he i l).neg_part
    ((((integrable_const (1:ℝ)).add (he2 i l)).add (hH i l)).const_mul η) p
  have h1 : Integrable (fun x => 1 + e i l x ^ 2) μ :=
    (integrable_const (1:ℝ)).add (he2 i l)
  simp only [Pi.add_apply,integral_const_mul,integral_add h1 (hH i l),
    integral_add (integrable_const _) (he2 i l),integral_const,smul_eq_mul,mul_one] at q
  exact q.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (hs i l)) (hm i l)) hη.le)


/-- Conditional conclusion of the volume argument. Here μ is the measure
on the whole coupling interval, ν its restriction to the smaller interval.
The lattice inputs are the moments, the bounded-deficit sign, the shift
inequality and the signed endpoint bound. κ includes the factor four. -/
theorem limit [IsFiniteMeasure μ] {ν : Measure X} (hν : ν ≤ μ)
    {H e κ : ℕ → ℕ → X → ℝ} {U : ℕ → ℝ} {k : ℕ} {a b r C M : ℝ}
    (hM : 0 ≤ M) (he : ∀ i l, Integrable (e i l) μ)
    (he2 : ∀ i l, Integrable (fun x => e i l x ^ 2) μ)
    (hH : ∀ i l, Integrable (H i l) μ) (hp : ∀ i l, ∀ᵐ x ∂μ, 0 ≤ H i l x)
    (meas : ∀ i, Measurable (H i 0))
    (hs : ∀ i l, (∫ x, e i l x ^ 2 ∂μ) ≤ M) (hm : ∀ i l, (∫ x, H i l x ∂μ) ≤ M)
    (sign : ∀ η : ℝ, 0 < η → ∀ t : ℝ,
      ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, H i l x ≤ t → -e i l x ≤ η)
    (hk : 0 < k) (hr : 0 ≤ r) (hlt : r < 1) (hu : ∀ i, 0 ≤ U i)
    (step : ∀ i, U (i+k) ≤ r * (U i + C * (⨆ l, ∫ x, max (-e i l x) 0 ∂μ)))
    (ha : 0 < a) (hb : 0 ≤ b) (hκ : ∀ i l, ∀ᵐ x ∂ν, a ≤ κ i l x ∧ κ i l x ≤ b)
    (hw : ∀ i l, Integrable (fun x => κ i l x * e i l x) ν)
    (hend : ∀ i l, (∫ x, κ i l x * e i l x ∂ν) ≤ U i) :
    Tendsto U atTop (𝓝 0) ∧
    Tendsto (fun i => ⨆ l, ∫ x, |e i l x| ∂ν) atTop (𝓝 0) ∧
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂ν,
      Tendsto (fun i => e (ns i) 0 x) atTop (𝓝 0) ∧
      ∃ (φ : ℕ → ℕ) (m : ℕ), StrictMono φ ∧ (∀ i, H (ns (φ i)) 0 x < m) ∧
        Tendsto (fun i => e (ns (φ i)) 0 x) atTop (𝓝 0) := by
  let E := fun i => ⨆ l, ∫ x, max (-e i l x) 0 ∂μ
  obtain ⟨maj,hE⟩ := negative hM he he2 hH hp hs hm sign
  have hU := recursion hk hr hlt hu step hE
  have bd (i l : ℕ) : (∫ x, |e i l x| ∂ν) ≤ (U i + 2*b*E i)/a := by
    rw [le_div_iff₀ ha,mul_comm]
    exact energy_bound hb (hκ i l) ((he i l).mono_measure hν) (hw i l) (hend i l)
      ((integral_mono_measure hν (Eventually.of_forall fun x => le_max_right _ _) (he i l).neg_part).trans
        (maj i l))
  have small : Tendsto (fun i => (U i + 2*b*E i)/a) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_div] using (hU.add (hE.const_mul (2*b))).div_const a
  refine ⟨hU,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun i => ?_) (fun i => ciSup_le (bd i))
    have hb' : BddAbove (Set.range fun l => ∫ x, |e i l x| ∂ν) :=
      ⟨_,by rintro _ ⟨j,rfl⟩; exact bd i j⟩
    exact le_ciSup_of_le hb' 0 (integral_nonneg fun x => abs_nonneg _)
  · have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun i => integral_nonneg (μ:=ν) fun x => abs_nonneg (e i 0 x)) (fun i => bd i 0)
    have m (i : ℕ) : (∫⁻ x, ENNReal.ofReal (H i 0 x) ∂ν) ≤ ENNReal.ofReal M := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hH i 0).mono_measure hν)
        (ae_mono hν (hp i 0))]
      exact ENNReal.ofReal_le_ofReal ((integral_mono_measure hν (hp i 0) (hH i 0)).trans (hm i 0))
    obtain ⟨ns,hns,good⟩ := select (e:=fun i => e i 0) (fun i => (he i 0).mono_measure hν)
      t (fun i => (meas i).ennreal_ofReal) ENNReal.ofReal_lt_top m
    refine ⟨ns,hns,?_⟩
    filter_upwards [good] with x hx
    obtain ⟨tx,φ,m,hφ,hf,tφ⟩ := hx
    refine ⟨tx,φ,m,hφ,fun i => ?_,tφ⟩
    have p := hf i
    rw [← ENNReal.ofReal_natCast] at p
    exact lt_of_not_ge fun h => p.not_ge (ENNReal.ofReal_le_ofReal h)

end Paper.Vacuum
