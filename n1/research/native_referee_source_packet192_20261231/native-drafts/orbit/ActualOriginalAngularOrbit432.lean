import TargetReconstruction.Rotation.Integrate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The original ScheduleSymmetry §7(a,b) route, on the literal
TargetReconstruction point and label convention. This bypasses the
large-radius stress-rate argument: the original complete angular
shell identity is tested against the actual separated approximate
identities. Point smoothness is only the pre-rotation smoothness. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex MeasureTheory Filter
open scoped Topology ContDiff BigOperators ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V}
variable {k : ℕ}

/-- The finite product mollifier weights used at an injective
coordinate tuple. In the original source take the product of real,
nonnegative unit-integral compact smooth bumps, centered separately
on the k insertions. All support radii shrink in the target frame. -/
structure ActualPointWeights (x : Fin k → Space) where
  weight : ℕ → (Fin k → Space) → ℝ
  nonneg : ∀ q y, 0 ≤ weight q y
  integrable : ∀ q, Integrable (weight q)
  mass : ∀ q, ∫ y, weight q y = 1
  shrinking : ∀ r > 0, ∀ᶠ q in atTop,
    ∀ y, weight q y ≠ 0 → dist y x < r

/-- Exact approximate-identity read; no global continuity, and no
behavior of correlations on the diagonals is needed. -/
theorem actual_weighted_point_read {x : Fin k → Space}
    (b : ActualPointWeights x) (F : (Fin k → Space) → ℂ)
    (hF : ContinuousAt F x)
    (hInt : ∀ q, Integrable (fun y => (b.weight q y : ℂ) * F y)) :
    Tendsto (fun q => ∫ y, (b.weight q y : ℂ) * F y) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hc : ∀ᶠ y in 𝓝 x, dist (F y) (F x) < e/2 :=
    hF.eventually (Metric.ball_mem_nhds _ (half_pos he))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hc
  filter_upwards [b.shrinking r hr] with q hq
  have hConst : Integrable (fun y => (b.weight q y : ℂ) * F x) :=
    (b.integrable q).ofReal.mul_const _
  have hnorm : (∫ y, (b.weight q y : ℂ) * F x) = F x := by
    rw [integral_mul_const, integral_ofReal, b.mass]
    simp
  rw [dist_eq_norm, ← hnorm, ← integral_sub (hInt q) hConst]
  have hle : ‖∫ y, (b.weight q y : ℂ) * F y -
      (b.weight q y : ℂ) * F x‖ ≤ ∫ y, (e/2) * b.weight q y := by
    apply norm_integral_le_of_norm_le ((b.integrable q).const_mul _)
    exact Eventually.of_forall fun y => by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (b.nonneg q y)]
      by_cases hz : b.weight q y = 0
      · simp [hz]
      · have hh : ‖F y - F x‖ ≤ e/2 := by
          have h := hb (show y ∈ Metric.ball x r from hq y hz)
          exact le_of_lt (by simpa only [dist_eq_norm] using h)
        calc
          _ ≤ b.weight q y * (e/2) := mul_le_mul_of_nonneg_left hh (b.nonneg q y)
          _ = _ := mul_comm _ _
  rw [integral_const_mul, b.mass, mul_one] at hle
  exact lt_of_le_of_lt hle (half_lt_self he)

/-- The configuration space used by the original separated source is
open, including the empty word. No order of Euclidean times is imposed. -/
theorem actual_open_config : IsOpen {x : Fin k → Space | Function.Injective x} := by
  have e : {x : Fin k → Space | Function.Injective x} =
      ⋂ i : Fin k, ⋂ j : Fin k, {x | i=j ∨ x i ≠ x j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i j
      by_cases hij : i=j
      · exact Or.inl hij
      · exact Or.inr (fun hh => hij (h hh))
    · intro h i j hij
      exact (h i j).resolve_right (fun hh => hh hij)
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i=j
  · simp [h]
  · simpa only [h,false_or] using
      (isClosed_eq (continuous_apply i : Continuous (fun x : Fin k → Space => x i))
        (continuous_apply j : Continuous (fun x : Fin k → Space => x j))).isOpen_compl

private def direction (i : Fin k) (μ : Fin 4) : Fin k → Space :=
  Pi.single i (EuclideanSpace.single μ 1)

private theorem actual_deriv_read (h : RightAngles o G) (u : Fin k → V)
    (y : Fin k → Space) (hy : Function.Injective y) (i : Fin k) (μ : Fin 4) :
    deriv (fun t : ℝ => G k (Function.update y i (y i + t • EuclideanSpace.single μ 1)) u) 0 =
      fderiv ℝ (fun z => G k z u) y (direction i μ) := by
  have hd : DifferentiableAt ℝ (fun z => G k z u) y :=
    ((h.smooth k u).differentiableOn (by simp) y hy).differentiableAt
      (actual_open_config.mem_nhds hy)
  have hp : HasDerivAt (fun t : ℝ => y + t • direction i μ) (direction i μ) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (direction i μ)).const_add y
  have he (t : ℝ) : y + t • direction i μ =
      Function.update y i (y i + t • EuclideanSpace.single μ 1) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [direction]
    · simp [direction,hj]
  have d := (show DifferentiableAt ℝ (fun z => G k z u)
      (y + (0:ℝ) • direction i μ) by simpa using hd).hasFDerivAt.comp_hasDerivAt 0 hp
  have d' : HasDerivAt (fun t : ℝ => G k (y + t • direction i μ) u)
      (fderiv ℝ (fun z => G k z u) y (direction i μ)) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using d
  simpa only [he] using d'.deriv

/-- The literal infinitesimal is continuous at every separated
tuple, derived from RightAngles.smooth, not from rotation covariance. -/
theorem actual_infinitesimal_continuous (h : RightAngles o G)
    (S : Fin 4 → Fin 4 → V → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V) (hx : Function.Injective x) :
    ContinuousAt (fun y => infinitesimal G S ρ σ y u) x := by
  have hn := actual_open_config.mem_nhds hx
  have hd (i : Fin k) (μ : Fin 4) : ContinuousAt
      (fun y => deriv (fun t : ℝ => G k
        (Function.update y i (y i + t • EuclideanSpace.single μ 1)) u) 0) x := by
    have hf := ((h.smooth k u).continuousOn_fderiv_of_isOpen actual_open_config
      (by simp) x hx).continuousAt hn
    apply (hf.clm_apply (continuousAt_const (y := direction i μ))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact actual_deriv_read h u y hy i μ
  have hp (i : Fin k) (μ : Fin 4) :
      ContinuousAt (fun y : Fin k → Space => (y i μ : ℂ)) x := by fun_prop
  have hl (i : Fin k) : ContinuousAt
      (fun y => G k y (Function.update u i (S ρ σ (u i)))) x :=
    ((h.smooth k (Function.update u i (S ρ σ (u i)))).continuousOn x hx).continuousAt hn
  let f (i : Fin k) (y : Fin k → Space) : ℂ :=
    (y i ρ : ℂ) * deriv (fun t : ℝ => G k
      (Function.update y i (y i + t • EuclideanSpace.single σ 1)) u) 0 -
    (y i σ : ℂ) * deriv (fun t : ℝ => G k
      (Function.update y i (y i + t • EuclideanSpace.single ρ 1)) u) 0 +
    G k y (Function.update u i (S ρ σ (u i)))
  have hterm (i : Fin k) : ContinuousAt (f i) x :=
    (((hp i ρ).mul (hd i σ)).sub ((hp i σ).mul (hd i ρ))).add (hl i)
  have hs (a : Finset (Fin k)) : ContinuousAt (fun y => ∑ i ∈ a, f i y) x := by
    induction a using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x := x) (y := (0:ℂ)))
    | insert i a hi ih =>
      simpa only [Finset.sum_insert hi] using (hterm i).add ih
  exact hs Finset.univ

/-- Convert the explicitly integrated global original angular identity
to the exact #2288 point generator. The finite integrals vanish on
the *same* physical point functional and the literal target
infinitesimal expression, not on an independently fitted orbit.
The previous lemma supplies the limiting operation itself. -/
theorem actual_shell_point_infinitesimal
    (S : Fin 4 → Fin 4 → V → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V)
    (b : ActualPointWeights x)
    (hcont : ContinuousAt (fun y => infinitesimal G S ρ σ y u) x)
    (hint : ∀ q, Integrable (fun y =>
      (b.weight q y : ℂ) * infinitesimal G S ρ σ y u))
    (hWard : ∀ q, ∫ y, (b.weight q y : ℂ) *
      infinitesimal G S ρ σ y u = 0) :
    infinitesimal G S ρ σ x u = 0 := by
  have hl := actual_weighted_point_read b
    (fun y => infinitesimal G S ρ σ y u) hcont hint
  have hf : (fun q => ∫ y, (b.weight q y : ℂ) *
      infinitesimal G S ρ σ y u) = fun _ : ℕ => 0 := funext hWard
  rw [hf] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

/-- Exact target receiver for the original (not #2288 large-box-rate)
route. All label/phase and low normalization choices are encoded
once in the same fixed Ops and the same actual physical G. The
mollifier and global shell identity are explicit finite operands;
the integration from generators uses the original coordinate planes
and all unitary pairs. -/
theorem euclideanFromOriginalAngularShell
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ)
    (h : RightAngles o G) (l : StressLaws o G T S n)
    (source : ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V),
      Function.Injective x →
      ∃ b : ActualPointWeights x,
        (∀ q, Integrable (fun y => (b.weight q y : ℂ) *
          infinitesimal G S ρ σ y u)) ∧
        (∀ q, ∫ y, (b.weight q y : ℂ) *
          infinitesimal G S ρ σ y u = 0)) : Euclidean o G := by
  apply rotationFromInfinitesimal V o G T S n h l
  intro ρ σ ne k x u hx
  obtain ⟨b,hi,hw⟩ := source ρ σ ne k x u hx
  exact actual_shell_point_infinitesimal S ρ σ x u b
    (actual_infinitesimal_continuous h S ρ σ x u hx) hi hw

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_weighted_point_read
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_infinitesimal_continuous
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_shell_point_infinitesimal
#print axioms TargetReconstruction.Rotation.ActualOriginal.euclideanFromOriginalAngularShell
