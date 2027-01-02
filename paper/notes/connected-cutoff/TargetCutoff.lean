import Paper.Step03
import ConnectedCutoff

/-! Comparison within the doubled-link target of Paper.Target. The jumping
constraint is imposed on fine plaquettes. The overlap uses the two-link fields
throughout. In particular this module makes no change of fermion variables. -/
namespace Paper.ConnectedCutoff
open MeasureTheory Filter Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ} {β : ℝ}

/-- The unnormalized density in the target lattice integral. -/
def reading (β : ℝ) (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) : ℂ :=
  wilsonWeight β c U * berezin
    (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)

theorem finite (hc : IsCutoff c) {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (reading β c O) (gaugeMeasure (N*2)) :=
  (step03 (N:=N)).2.2.2 β c hc O hO

/-- The signed Berezin denominator does not vanish on ANY neighborhood
of the trivial configuration, even for a discontinuous mask. -/
theorem vacuum_ne (hc : IsCutoff c) {s : Set (GaugeField (N*2))}
    (hs : s ∈ 𝓝 (trivialField (N*2))) :
    (∫ U in s, reading (N:=N) β c (fun _ => 1) U ∂gaugeMeasure (N*2)) ≠ 0 := by
  let w := wilsonFamily N β hc
  let f : GaugeField (N*2) → ℝ := fun U =>
    w.density U * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
  have hf : ∀ U, (w.density U : ℂ) * 1 * gluinoIntegral (opposite N) (fermionLinks U) 0 0 =
      (f U : ℂ) := by
    intro U
    by_cases h : w.density U = 0
    · simp [f,h]
    have r := Complex.conj_eq_iff_re.mp
      (gluino_real (opposite N) (fermionLinks U) (w.regular U h) 0)
    simp only [f,mul_one]
    rw [Complex.ofReal_mul,r]
  have hi : Integrable f (gaugeMeasure (N*2)) := by
    refine (functional_integrable w (opposite N) 0 0 (fun _ => 1) continuous_const).re.congr
      (ae_of_all _ fun U => ?_)
    change ((w.density U : ℂ) * 1 * gluinoIntegral (opposite N) (fermionLinks U) 0 0).re = f U
    rw [hf,Complex.ofReal_re]
  have nn : ∀ U, 0 ≤ f U := by
    intro U
    by_cases h : w.density U = 0
    · simp [f,h]
    exact mul_nonneg (w.nonneg U)
      (Complex.le_def.mp (gluino_nonneg (opposite N) _ (w.regular U h))).1
  have pos : 0 < ∫ U in s, f U ∂gaugeMeasure (N*2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ nn) hi.integrableOn]
    have ho : IsOpen {U | w.density U ≠ 0} := isOpen_ne_fun w.continuous continuous_const
    have hw : {U | w.density U ≠ 0} ∈ 𝓝 (trivialField (N*2)) :=
      ho.mem_nhds w.free.ne'
    have hreg : {U | Regular (fermionLinks U)} ∈ 𝓝 (trivialField (N*2)) :=
      Filter.mem_of_superset hw fun U h => w.regular U h
    have hat : ContinuousAt (fun U : GaugeField (N*2) =>
        (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re) (trivialField (N*2)) :=
      continuous_re.continuousAt.comp
        (((integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn
          fun _ h => h).continuousAt hreg)
    have hp := hat.eventually (lt_mem_nhds (show (0:ℝ) <
        (gluinoIntegral (opposite N) (fermionLinks (trivialField (N*2))) 0 0).re by
      rw [links_trivial]
      exact (Complex.lt_def.mp (gluino_free (N:=N) (opposite N))).1))
    apply Measure.measure_pos_of_mem_nhds _ (x := trivialField (N*2))
    filter_upwards [hp,hw,hs] with U a b d
    exact ⟨mul_ne_zero b (ne_of_gt a),d⟩
  have eq : (∫ U in s, reading (N:=N) β c (fun _ => 1) U ∂gaugeMeasure (N*2)) =
      ((∫ U in s, f U ∂gaugeMeasure (N*2) : ℝ) : ℂ) * massIntegral N := by
    rw [← integral_complex_ofReal,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    change reading (N:=N) β c (fun _ => 1) U = (f U : ℂ) * massIntegral N
    rw [← hf U]
    change (w.density U : ℂ) * berezin (gaussian _ * 1) = (w.density U : ℂ) * 1 * _ * _
    by_cases h : w.density U = 0
    · simp [h]
    have e := gluino_berezin (opposite N) (fermionLinks U) (w.regular U h) 0
    rw [massless] at e
    rw [mul_one,mul_one,mul_assoc,e]
  rw [eq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') mass_ne

/-- Only the orientations present in wilsonWeight are needed. -/
def collar (N : ℕ+) (t : ℝ) : Set (GaugeField (N*2)) :=
  {U | ∀ p : Lattice (N*2) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
    size (plaquette U p.1 p.2.1 p.2.2) ≤ t}

theorem collar_closed (N : ℕ+) (t : ℝ) : IsClosed (collar N t) := by
  simp only [collar,Set.setOf_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_subtype_val.comp
    (plaquette_continuous _ _ _)).sub continuous_const).norm continuous_const

theorem collar_nhds (N : ℕ+) {t : ℝ} (ht : 0 < t) :
    collar N t ∈ 𝓝 (trivialField (N*2)) := by
  have h (p : Lattice (N*2) × Fin 4 × Fin 4) :
      ∀ᶠ U in 𝓝 (trivialField (N*2)), size (plaquette U p.1 p.2.1 p.2.2) < t := by
    have hcont : Continuous fun U : GaugeField (N*2) =>
        size (plaquette U p.1 p.2.1 p.2.2) :=
      ((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub continuous_const).norm
    exact hcont.continuousAt.eventually (gt_mem_nhds (by
      simp [plaquette_trivial,size,ht]))
  filter_upwards [Filter.eventually_all.mpr h] with U hu
  exact fun p _ => (hu p).le

/-- Exact weight equality, including configurations on the wall. -/
theorem restrict_weight {t : ℝ} (plateau : ∀ g, size g ≤ t → c g = 1)
    (U : GaugeField (N*2)) :
    wilsonWeight β (fun g => if size g ≤ t then 1 else 0) U =
      (collar N t).indicator (wilsonWeight β c) U := by
  by_cases h : U ∈ collar N t
  · rw [Set.indicator_of_mem h]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.2.1 < p.2.2
    · simp only [if_pos hp,if_pos (h p hp),plateau _ (h p hp)]
    · simp only [if_neg hp]
  · rw [Set.indicator_of_notMem h]
    change ¬ ∀ p : Lattice (N*2) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      size (plaquette U p.1 p.2.1 p.2.2) ≤ t at h
    obtain ⟨p,hp⟩ := not_forall.mp h
    obtain ⟨lt,bad⟩ := Classical.not_imp.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp only [if_pos lt,if_neg bad,mul_zero])

theorem restrict_mark {t : ℝ} (plateau : ∀ g, size g ≤ t → c g = 1)
    (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β (fun g => if size g ≤ t then 1 else 0) O =
      ∫ U in collar N t, reading β c O U ∂gaugeMeasure (N*2) := by
  rw [← integral_indicator (collar_closed N t).measurableSet]
  unfold latticeIntegral
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [restrict_weight (β:=β) (N:=N) plateau U]
  by_cases h : U ∈ collar N t
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,Complex.ofReal_zero,zero_mul]

/-- The complement insertion compares the actual target integral with a sharp
collar at the same beta, spacing and marked polynomial. -/
theorem compare {t : ℝ} (ht : 0 < t) (hc : IsCutoff c)
    (plateau : ∀ g, size g ≤ t → c g = 1)
    {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    let hard := fun g => if size g ≤ t then (1:ℝ) else 0
    expectation β c O - expectation β hard O =
      (∫ U in (collar N t)ᶜ, reading β c O U -
        expectation β hard O * reading β c (fun _ => (1 : Grassmann N)) U
        ∂gaugeMeasure (N*2)) / latticeIntegral (N:=N) β c (fun _ => 1) := by
  have h := remove_one (finite (β:=β) hc hO)
    (finite (N:=N) (β:=β) hc (tame_const 1)) (collar_closed N t).measurableSet
    (Set.subset_univ _) (vacuum_ne hc Filter.univ_mem) (vacuum_ne hc (collar_nhds N ht))
  rw [setIntegral_univ,setIntegral_univ,← Set.compl_eq_univ_sdiff] at h
  dsimp only
  unfold expectation
  rw [restrict_mark plateau O,restrict_mark (N:=N) plateau (fun _ => 1)]
  exact h

end
end Paper.ConnectedCutoff
