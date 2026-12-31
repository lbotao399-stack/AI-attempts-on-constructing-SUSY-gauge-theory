import TargetReconstruction.FluxInputs.Nodes

namespace TargetReconstruction.Flux.Algebra
open Complex MeasureTheory Filter Paper Metric
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {i : Fin k} {f : Space → ℝ}

structure Cut (x : Fin k → Space) (i : Fin k) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  one : ∀ᶠ p in 𝓝 (x i), f p = 1
  zero : ∀ n, n ≠ i → ∀ᶠ p in 𝓝 (x n), f p = 0

/-- A ball about one insertion can avoid all other insertions. -/
theorem cut_exists (hx : Function.Injective x) (i : Fin k) : ∃ f, Cut x i f := by
  let s := x '' {n | n ≠ i}
  have h : sᶜ ∈ 𝓝 (x i) := by
    apply (Set.finite_univ.subset (Set.subset_univ {n | n ≠ i}) |>.image x).isClosed.isOpen_compl.mem_nhds
    rintro ⟨n,hn,e⟩
    exact hn (hx e)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump (x i) := ⟨r/3,r/2,by positivity,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,b.eventuallyEq_one,?_⟩
  intro n hn
  have d : r ≤ dist (x n) (x i) := le_of_not_gt fun hn' => hs hn' ⟨n,hn,rfl⟩
  have l : r/2 < dist (x n) (x i) := by linarith
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds l)] with p hp
  exact b.zero_of_le_dist (le_of_lt hp)

/-- Pulling back a cutoff along an isometry preserves its prescribed values. -/
theorem Cut.comp (R : Space ≃ₗᵢ[ℝ] Space) (h : Cut (R ∘ x) i f) : Cut x i (f ∘ R) :=
  ⟨h.smooth.comp R.toContinuousLinearEquiv.contDiff,h.compact.comp_homeomorph R.toHomeomorph,
   (R.continuous.tendsto _).eventually h.one,
   fun n hn => (R.continuous.tendsto _).eventually (h.zero n hn)⟩

/-- The derivative vanishes on a neighborhood of each insertion. -/
theorem Cut.flat (h : Cut x i f) (n : Fin k) : fderiv ℝ f =ᶠ[𝓝 (x n)] 0 := by
  have e : ∃ c : ℝ, f =ᶠ[𝓝 (x n)] fun _ => c := by
    by_cases a : n = i
    · subst n; exact ⟨1,h.one⟩
    · exact ⟨0,h.zero n a⟩
  obtain ⟨c,hc⟩ := e
  simpa using hc.fderiv (𝕜 := ℝ)

def sample (G : Points V) (x : Fin k → Space) (u : Fin k → V) (p : Space) : V →ₗ[ℂ] ℂ :=
  (G (k+1) (Fin.cons p x)).toLinearMap (Fin.cons 0 u) 0

/-- Evaluation in the first slot agrees with adjoining the current. -/
theorem sample_eq (G : Points V) (x : Fin k → Space) (u : Fin k → V) (p : Space) (v : V) :
    sample G x u p v = G (k+1) (Fin.cons p x) (Fin.cons v u) := by
  unfold sample
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

def term (G : Points V) (x : Fin k → Space) (u : Fin k → V) (f : Space → ℝ)
    (μ : Fin 4) (v : V) (p : Space) : ℂ :=
  (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) * sample G x u p v

/-- Each integrand extends continuously across the insertions by zero. -/
theorem integrable (E : Euclidean o G) (hx : Function.Injective x) (h : Cut x i f)
    (u : Fin k → V) (μ : Fin 4) (v : V) : Integrable (term G x u f μ v) := by
  have hc : Continuous (term G x u f μ v) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases e : p ∈ Set.range x
    · obtain ⟨n,rfl⟩ := e
      apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [h.flat n] with y hy
      simp [term,hy]
    · apply ContinuousAt.mul
      · exact (continuous_ofReal.comp ((h.smooth.continuous_fderiv (by simp)).clm_apply
          continuous_const)).continuousAt
      simp only [sample_eq]
      have co : Continuous (fun q : Space => (Fin.cons q x : Fin (k+1) → Space)) := by
        apply continuous_pi
        intro j
        cases j using Fin.cases <;> simp <;> fun_prop
      have hc := (E.smooth _ (Fin.cons v u)).continuousOn.comp
        (co.continuousOn (s := (Set.range x)ᶜ)) (fun _ hq => Fin.cons_injective_of_injective hq hx)
      exact hc.continuousAt ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds e)
  apply hc.integrable_of_hasCompactSupport
  apply h.compact.mono'
  intro p hp
  by_contra hn
  exact hp (by simp [term,fderiv_of_notMem_tsupport ℝ hn])

def density (G : Points V) (x : Fin k → Space) (u : Fin k → V) (f : Space → ℝ)
    (J : Fin 4 → V) (p : Space) : ℂ :=
  ∑ μ, (if μ = 3 then 1 else -I : ℂ) * term G x u f μ (J μ) p

/-- The flux density is integrable as a finite sum of integrable components. -/
theorem density_int (E : Euclidean o G) (hx : Function.Injective x) (h : Cut x i f)
    (u : Fin k → V) (J : Fin 4 → V) : Integrable (density G x u f J) :=
  integrable_finsetSum _ fun μ _ => (integrable E hx h u μ (J μ)).const_mul _

/-- The bump identity writes the varied correlation as one integral. -/
theorem bump_eq (E : Euclidean o G) (hx : Function.Injective x) (h : Cut x i f)
    (u : Fin k → V) {J : Fin 4 → V} {D : Module.End ℂ V} (b : Bump o G J D) :
    G k x (hit o D i u) = -(∫ p, density G x u f J p) := by
  rw [← b k u x hx i f h.smooth h.compact h.one h.zero]
  unfold density
  rw [integral_finsetSum _ fun μ _ => (integrable E hx h u μ (J μ)).const_mul _]
  simp only [integral_const_mul,term,sample_eq]

end
end TargetReconstruction.Flux.Algebra
