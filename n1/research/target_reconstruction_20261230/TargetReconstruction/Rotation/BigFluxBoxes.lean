import TargetReconstruction.Rotation.Nodes
import TargetReconstruction.FluxInputs.BumpCurrent
import TargetReconstruction.FluxInputs.BumpGeometry

/-! # Local and outer fluxes of a current with finitely many singularities -/

namespace TargetReconstruction.Rotation
open Complex MeasureTheory Filter Paper Flux.Bump
open scoped Topology ContDiff
noncomputable section
namespace Boxes

variable {k : ℕ} {x : Fin k → Space} {i : Fin k} {r : ℝ}
    {f : Space → ℝ} {U : Fin 4 → Space → ℂ}

structure Cut (x : Fin k → Space) (i : Fin k) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  one : ∀ᶠ p in 𝓝 (x i), f p = 1
  zero : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0

theorem cut_exists (hx : Function.Injective x) (h : ∀ j μ, |x j μ| < r) (i : Fin k) :
    ∃ f, Cut x i f ∧ ∀ p : Space, ∀ μ, r ≤ |p μ| → f p = 0 := by
  have ha : ∀ᶠ p in 𝓝 (x i), ∀ μ, |p μ| < r :=
    eventually_all.mpr fun μ =>
      (EuclideanSpace.proj μ).continuous.abs.continuousAt.eventually (gt_mem_nhds (h i μ))
  have hb : ∀ᶠ p in 𝓝 (x i), ∀ j, j ≠ i → p ≠ x j := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · simp [e]
    filter_upwards [eventually_ne_nhds (hx.ne (Ne.symm e))] with p hp _
    exact hp
  obtain ⟨ε, he, hs⟩ := Metric.eventually_nhds_iff.mp (ha.and hb)
  let b : ContDiffBump (x i) := ⟨ε/4, ε/2, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, b.eventuallyEq_one, ?_⟩, ?_⟩
  · intro j hj
    have hd : ε/2 < dist (x j) (x i) :=
      (half_lt_self he).trans_le (le_of_not_gt fun ht => (hs ht).2 j hj rfl)
    filter_upwards [(continuous_id.dist (continuous_const (y := x i))).continuousAt.eventually
      (lt_mem_nhds hd)] with p hp
    exact b.zero_of_le_dist (le_of_lt hp)
  · intro p μ hp
    exact b.zero_of_le_dist ((half_lt_self he).le.trans
      (le_of_not_gt fun ht => hp.not_gt ((hs ht).1 μ)))

theorem Cut.integrable (hf : Cut x i f)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p) :
    Integrable (density f U) := by
  have hz (j : Fin k) : ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a := by
    by_cases e : j = i
    · subst j
      exact ⟨1, hf.one⟩
    exact ⟨0, hf.zero j e⟩
  exact integrable_finsetSum _ fun μ _ => integrable_term hf.smooth hf.compact hz hu μ

def charge (f : Space → ℝ) (U : Fin 4 → Space → ℂ) := -(∫ p, density f U p)

theorem surface {c : Space} (hr : 0 < r)
    (h : ∀ μ z, z ∈ cube 3 r → ∀ a, |a| = r → f (point c (Fin.insertNth μ a z)) = 1) :
    fluxOut (fun μ => f • U μ) c r = fluxOut U c r := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have he (a : ℝ) (ha : |a| = r) :
      (f • U μ) (point c (μ.insertNth a z)) = U μ (point c (μ.insertNth a z)) := by
    change f (point c (μ.insertNth a z)) • U μ (point c (μ.insertNth a z)) = _
    rw [h μ z hz a ha, one_smul]
  exact congrArg₂ (· - ·) (he r (abs_of_pos hr)) (he (-r) (by rw [abs_neg, abs_of_pos hr]))

theorem local_flux (hf : Cut x i f)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), fluxOut U (x i) s = charge f U := by
  filter_upwards [self_mem_nhdsWithin, small_cube hf.one] with s hs hbox
  have hr : 0 < s := hs
  obtain ⟨g, hg, hgs, hgz, he, he'⟩ := excise hr hf.smooth hf.compact hf.zero
  symm
  refine (exterior (F := fun μ => g • U μ)
    (fun μ => smooth_mul (hu μ) hg hgz) (fun _ => hgs.smul_right)
    (x i) hr (hf.integrable hu) ?_ ?_).trans (surface hr ?_)
  · intro y hy
    simp [density, (zero_near (hbox y hy)).eq_of_nhds]
  · intro y hy
    rw [div_mul hg hgz hu hd]
    simp only [density, (he' y hy).fderiv_eq]
  · intro μ z hz a ha
    obtain ⟨hm, hd'⟩ := face (x i) μ hz ha
    exact (he _ hd').trans (hbox _ hm).self_of_nhds

theorem charge_eq (hf : Cut x i f)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) {z : ℂ}
    (hl : Tendsto (fluxOut U (x i)) (𝓝[>] 0) (𝓝 z)) :
    charge f U = z :=
  tendsto_nhds_unique tendsto_const_nhds (hl.congr' (local_flux hf hu hd))

theorem outer (hr : 0 < r) {b : Fin k → Space → ℝ}
    (hb : ∀ i, Cut x i (b i)) (hs : ∀ i (p : Space) μ, r ≤ |p μ| → b i p = 0)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) :
    fluxOut U 0 r = ∑ i, charge (b i) U := by
  let g := fun p => 1 - ∑ i, b i p
  have hb' : ContDiff ℝ ∞ (fun p => ∑ i, b i p) := ContDiff.sum fun i _ => (hb i).smooth
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub hb'
  have hz (j : Fin k) : g =ᶠ[𝓝 (x j)] 0 := by
    have ha : ∀ᶠ p in 𝓝 (x j), ∀ i, b i p = if j = i then 1 else 0 := by
      apply eventually_all.mpr
      intro i
      by_cases e : j = i
      · subst i
        simpa using (hb j).one
      simpa [e] using (hb i).zero j e
    filter_upwards [ha] with p hp
    simp [g, hp]
  have he (p : Space) (μ : Fin 4) (hp : r ≤ |p μ|) : g p = 1 := by
    simp [g, fun i => hs i p μ hp]
  have hface : fluxOut (fun μ => g • U μ) 0 r = fluxOut U 0 r := by
    apply surface hr
    intro μ z _ a ha
    apply he _ μ
    simp [point, ha]
  have hout (y : Coord) (hy : y ∉ cube 4 r) : density g U (point 0 y) = 0 := by
    rw [mem_cube] at hy
    push Not at hy
    obtain ⟨μ, hμ⟩ := hy
    have hq : r < |point 0 y μ| := by simpa [point] using hμ
    have hh : ∀ᶠ p in 𝓝 (point 0 y), g p = 1 := by
      filter_upwards [(EuclideanSpace.proj μ).continuous.abs.continuousAt.eventually
        (lt_mem_nhds hq)] with p hp
      exact he p μ (le_of_lt hp)
    simp [density, (zero_near hh).eq_of_nhds]
  have hsum (p : Space) : density g U p = -∑ i, density (b i) U p := by
    have hder : fderiv ℝ g p = -∑ i, fderiv ℝ (b i) p := by
      unfold g
      rw [fderiv_fun_sub (differentiableAt_const _) (hb'.differentiable (by simp) p),
        fderiv_fun_sum (fun i _ => (hb i).smooth.differentiable (by simp) p)]
      simp
    unfold density
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    simp only [hder, neg_apply, sum_apply, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib]
  calc
    _ = ∫ y in cube 4 r, div (fun μ => g • U μ) (point 0 y) :=
      hface.symm.trans (box (fun μ => smooth_mul (hu μ) hg hz) 0 hr).symm
    _ = ∫ y in cube 4 r, density g U (point 0 y) :=
      setIntegral_congr_fun measurableSet_Icc fun _ _ => div_mul hg hz hu hd _
    _ = ∫ y : Coord, density g U (point 0 y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hout
    _ = ∫ p, density g U p := integral_point _ _
    _ = _ := by
      simp only [hsum, integral_neg, charge, Finset.sum_neg_distrib]
      rw [integral_finsetSum _ fun i _ => (hb i).integrable hu]


end Boxes
end
end TargetReconstruction.Rotation
