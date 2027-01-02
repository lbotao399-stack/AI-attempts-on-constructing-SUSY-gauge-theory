import OrbitScalar
import OrbitProbability

/-! # Bounds for gauge readings relative to the Haar law at the retained scale -/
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

section Pull
variable {N M : Side} (T : RG.StepData (More N) (More M)) (β : ℝ)
    (hp : T.IsKernel β SU.group)
    (f : GaugeField (N*2) → ℂ) (hm : Measurable f) {d : ℝ} (hb : ∀ U, ‖f U‖ ≤ d)

theorem integral_readLinks_real (g : GaugeField (N*2) → ℝ) (hg : Measurable g) :
    (∫ s : Orbit N, g (readLinks s) ∂city N) = ∫ U, g U ∂gaugeMeasure (N*2) := by
  have h := read_links_preserve N
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm

include hm hb hp in
theorem scalarPull_gauge_le {C : ℝ} (hC : ∀ U : Pane M, ∀ V : Pane N, T.density β U V ≤ C)
    (u : Orbit M) :
    ‖scalarPull T β (f ∘ readLinks) u‖ ≤ C * ∫ U, ‖f U‖ ∂gaugeMeasure (N*2) := by
  have hi : Integrable (f ∘ readLinks) (city N) :=
    Integrable.of_bound (hm.comp (read_links_preserve N).measurable).aestronglyMeasurable
      d (ae_of_all _ fun s => hb (readLinks s))
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul C) ?_).trans ?_
  · exact ae_of_all _ fun s => by
      rw [norm_smul, Real.norm_of_nonneg (hp.positive _ _)]
      exact mul_le_mul_of_nonneg_right (hC u.1 s.1) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (congrArg (C * ·) (integral_readLinks_real (N:=N) (fun U => ‖f U‖) hm.norm)).le

include hm hb hp in
theorem scalarPull_gauge_lower {c : ℝ} (hc : ∀ U : Pane M, ∀ V : Pane N, c ≤ T.density β U V)
    (hn : ∀ U, 0 ≤ (f U).re) (u : Orbit M) :
    c * (∫ U, (f U).re ∂gaugeMeasure (N*2)) ≤ (scalarPull T β (f ∘ readLinks) u).re := by
  have hi : Integrable (f ∘ readLinks) (city N) :=
    Integrable.of_bound (hm.comp (read_links_preserve N).measurable).aestronglyMeasurable
      d (ae_of_all _ fun s => hb (readLinks s))
  have hj : Integrable (fun s : Orbit N => T.density β u.1 s.1) (city N) :=
    (hp.integrable u.1).comp_fst _
  obtain ⟨C,hC⟩ := hp.bound
  have hk : Integrable (fun s : Orbit N => T.density β u.1 s.1 • (f ∘ readLinks) s) (city N) :=
    hi.bdd_smul C hj.aestronglyMeasurable (ae_of_all _ fun s =>
      (Real.norm_of_nonneg (hp.positive u.1 s.1)).le.trans (hC _ _))
  rw [← integral_readLinks_real (N:=N) (fun U => (f U).re) (Complex.continuous_re.measurable.comp hm),← integral_const_mul]
  refine le_trans ?_ (integral_re hk).le
  refine integral_mono (hi.re.const_mul c) hk.re (fun s => ?_)
  change c * (f (readLinks s)).re ≤ (T.density β u.1 s.1 • f (readLinks s)).re
  rw [Complex.real_smul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hc u.1 s.1) (hn _)

theorem retained_scalar_lower (v : OrbitVector M) (g : Orbit M → ℂ)
    (hv : Integrable v (city M)) (hpos : ∀ᵐ u ∂city M, 0 ≤ beamZ M (v u))
    (hz : orbitValue v ≠ 0) (hg : Measurable g) {b : ℝ} (hg' : ∀ u, ‖g u‖ ≤ b)
    {t : ℝ} (ht : ∀ u, t ≤ (g u).re) :
    t ≤ (retainedRatio v (fun u => g u • (1 : FC (Single M)))).re := by
  have h1 : Integrable (fun u => beamZ M (v u)) (city M) :=
    (contraction M).integrable_comp hv
  have h2 := h1.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hg')
  have hn : 0 < orbitNorm v := (norm_pos_iff.mpr hz).trans_le (orbitNorm_value _)
  rw [← orbit_scalar_eq_retained,projected_real v hpos,Complex.div_ofReal_re,
    le_div_iff₀ hn,orbitNorm,← integral_const_mul]
  refine le_trans ?_ (integral_re h2).le
  refine integral_mono_ae (h1.norm.const_mul t) h2.re ?_
  filter_upwards [hpos] with u hu
  change t * ‖beamZ M (v u)‖ ≤ (g u * beamZ M (v u)).re
  calc
    _ ≤ (g u).re * ‖beamZ M (v u)‖ := mul_le_mul_of_nonneg_right (ht u) (norm_nonneg _)
    _ = _ := by rw [← Complex.re_mul_ofReal,← Complex.eq_coe_norm_of_nonneg hu]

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

variable (hf : Integrable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2)
      ((city (mid a B)).prod (city (mid b B))))
    (hv : Integrable v (city (mid b B)))
    (hpos : ∀ᵐ u ∂city _, 0 ≤ beamZ _ (v u))
    (f : GaugeField (mid a B * 2) → ℂ) (hm : Measurable f) {r : ℝ} (hb : ∀ U, ‖f U‖ ≤ r)

include h k g he hd hp hf hm hb
theorem forest_gauge_pull :
    gaugeReading (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B)) f =
      retainedRatio v (fun u => scalarPull T β (f ∘ readLinks) u • (1 : FC (Single (mid b B)))) :=
  (orbit_scalar_eq_retained _ (f ∘ readLinks)).trans
    (forest_scalar_retained P G T A D q d Q β M v h k g he hd hp (f ∘ readLinks)
      (hm.comp (read_links_preserve _).measurable) (fun s => hb (readLinks s)) hf)

include hv hpos

theorem forest_gauge_le {C : ℝ}
    (hC : ∀ U : Pane (mid b B), ∀ V : Pane (mid a B), T.density β U V ≤ C) :
    ‖gaugeReading (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B)) f‖ ≤
      C * ∫ U, ‖f U‖ ∂gaugeMeasure (mid a B * 2) := by
  rw [forest_gauge_pull P G T A D q d Q β M v h k g he hd hp hf f hm hb]
  exact retained_scalar_le v _ hv hpos (scalarPull_measurable T β _ hp
    (hm.comp (read_links_preserve _).measurable)) (scalarPull_gauge_le T β hp f hm hb hC)

theorem forest_gauge_lower (hz : orbitValue v ≠ 0) {c : ℝ}
    (hc : ∀ U : Pane (mid b B), ∀ V : Pane (mid a B), c ≤ T.density β U V)
    (hn : ∀ U, 0 ≤ (f U).re) :
    c * (∫ U, (f U).re ∂gaugeMeasure (mid a B * 2)) ≤
      (gaugeReading (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B)) f).re := by
  rw [forest_gauge_pull P G T A D q d Q β M v h k g he hd hp hf f hm hb]
  exact retained_scalar_lower v _ hv hpos hz (scalarPull_measurable T β _ hp
    (hm.comp (read_links_preserve _).measurable))
    (scalarPull_le T β (f ∘ readLinks) hp (fun s => hb (readLinks s)))
    (scalarPull_gauge_lower T β hp f hm hb hc hn)

end
end Paper.Occupied
