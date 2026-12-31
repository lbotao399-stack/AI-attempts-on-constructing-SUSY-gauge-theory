import ActualOriginalAngularOrbit432
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The original separated compact product test has literally one
ordinary four-dimensional unit-integral bump per insertion. It is
not an independently chosen joint mollifier. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper MeasureTheory Filter
open scoped Topology BigOperators ContDiff
noncomputable section
variable {k : ℕ}

/-- Assemble the actual original one-label compact tests into
the mass-one, nonnegative, shrinking product measure. The input
bounds may use a common radius, as in the actual physical choice.
The equality for the product integral is finite Fubini. -/
def actualProductPointWeights (x : Fin k → Space)
    (a : ℕ → Fin k → Space → ℝ)
    (ha : ∀ q i y, 0 ≤ a q i y)
    (hi : ∀ q i, Integrable (a q i))
    (hm : ∀ q i, ∫ y, a q i y = 1)
    (hs : ∀ r > 0, ∀ᶠ q in atTop,
      ∀ i y, a q i y ≠ 0 → dist y (x i) < r) :
    ActualPointWeights x where
  weight := fun q y => ∏ i, a q i (y i)
  nonneg := by
    intro q y
    exact Finset.prod_nonneg fun i _ => ha q i (y i)
  integrable := by
    intro q
    exact Integrable.fintype_prod (hi q)
  mass := by
    intro q
    rw [integral_fintype_prod_volume_eq_prod]
    simp [hm]
  shrinking := by
    intro r hr
    filter_upwards [hs r hr] with q hq
    intro y hy
    apply (dist_pi_lt_iff hr).2
    intro i
    apply hq i (y i)
    intro hz
    apply hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

/-- Literal four-dimensional centered test, with a fixed ratio of
inner/outer radii. Unit integral is the actual real Lebesgue integral. -/
def actualCenteredBump (x : Space) (R : ℝ) (hR : 0<R) : ContDiffBump x :=
  ⟨R/2,R,half_pos hR,half_lt_self hR⟩

def actualCenteredTest (x : Space) (R : ℝ) (hR : 0<R) : Space → ℝ :=
  (actualCenteredBump x R hR).normed volume

theorem actualCenteredTest_smooth (x : Space) (R : ℝ) (hR : 0<R) :
    ContDiff ℝ ∞ (actualCenteredTest x R hR) :=
  (actualCenteredBump x R hR).contDiff_normed

theorem actualCenteredTest_compact (x : Space) (R : ℝ) (hR : 0<R) :
    HasCompactSupport (actualCenteredTest x R hR) :=
  (actualCenteredBump x R hR).hasCompactSupport_normed

/-- Source-specific construction of weights from the actual compact
bump family. Choose every R q below one fourth of the separation,
which the global angular shell applies to. The shrinking limit is
the only radius hypothesis used here. -/
def actualBumpPointWeights (x : Fin k → Space) (R : ℕ → ℝ)
    (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0)) : ActualPointWeights x :=
  actualProductPointWeights x (fun q i => actualCenteredTest (x i) (R q) (hp q))
    (fun q i y => (actualCenteredBump (x i) (R q) (hp q)).nonneg_normed y)
    (fun q i => (actualCenteredBump (x i) (R q) (hp q)).integrable_normed)
    (fun q i => (actualCenteredBump (x i) (R q) (hp q)).integral_normed)
    (by
      intro r hr
      filter_upwards [hl.eventually (gt_mem_nhds hr)] with q hq
      intro i y hy
      have hb : y ∈ Function.support
          ((actualCenteredBump (x i) (R q) (hp q)).normed volume) := hy
      rw [ContDiffBump.support_normed_eq] at hb
      exact lt_trans (show dist y (x i)<R q from hb) hq)

/-- A common radius with 2R below all distinct-center distances
keeps the entire compact product support off the coincident locus. -/
theorem actual_separated_ball {x y : Fin k → Space} {R : ℝ}
    (hp : 0<R) (hsep : ∀ i j, i ≠ j → 2*R < dist (x i) (x j))
    (hy : dist y x ≤ R) : Function.Injective y := by
  have hh := (dist_pi_le_iff hp.le).1 hy
  intro i j hij
  by_contra hne
  have he : dist (x i) (x j) ≤ 2*R := by
    have h1 : dist (x i) (y i) ≤ R := by simpa only [dist_comm] using hh i
    have h2 : dist (y i) (x j) ≤ R := by rw [hij]; exact hh j
    linarith [dist_triangle (x i) (y i) (x j)]
  exact (not_lt_of_ge he) (hsep i j hne)

/-- Integrability of the actual source product times the infinitesimal
follows at finite q from compact separated support and original
pre-rotation smoothness. No bound is required on the diagonals. -/
theorem actualBumpInfinitesimalIntegrable
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (h : RightAngles o G)
    (S : Fin 4 → Fin 4 → V → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V)
    (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0))
    (hsep : ∀ q i j, i ≠ j → 2*R q < dist (x i) (x j)) (q : ℕ) :
    Integrable (fun y => ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
      infinitesimal G S ρ σ y u) := by
  let K := Metric.closedBall x (R q)
  let F : (Fin k → Space) → ℂ := fun y =>
    ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
      infinitesimal G S ρ σ y u
  have hsupport : Function.support F ⊆ K := by
    intro y hy
    apply (dist_pi_le_iff (hp q).le).2
    intro i
    have hnonzero : actualCenteredTest (x i) (R q) (hp q) (y i) ≠ 0 := by
      intro hz
      apply hy
      change ((∏ i, actualCenteredTest (x i) (R q) (hp q) (y i) : ℝ) : ℂ) *
        infinitesimal G S ρ σ y u = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
      simp
    have hh : y i ∈ Function.support
        ((actualCenteredBump (x i) (R q) (hp q)).normed volume) := hnonzero
    rw [ContDiffBump.support_normed_eq] at hh
    exact le_of_lt (show dist (y i) (x i)<R q from hh)
  have hc : ContinuousOn F K := by
    have hw : Continuous (fun y : Fin k → Space =>
        ((∏ i, actualCenteredTest (x i) (R q) (hp q) (y i) : ℝ) : ℂ)) := by
      have htest (i : Fin k) : Continuous (fun y : Fin k → Space =>
          actualCenteredTest (x i) (R q) (hp q) (y i)) :=
        ((actualCenteredTest_smooth (x i) (R q) (hp q)).continuous).comp
          (continuous_apply i)
      fun_prop
    intro y hy
    have hF := actual_infinitesimal_continuous h S ρ σ y u
      (actual_separated_ball (hp q) (hsep q) hy)
    exact ((hw.continuousAt).mul hF).continuousWithinAt
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp
    (hc.integrableOn_compact isCompact_closedBall)

/-- End of the literal original orbit path: only the actual global
shell identity tested at these compact product bumps is an analytic
source operand, together with the actual right-angle/stress carrier.
All bump normalization, shrinking, integrability, point continuity,
point limit and plane-group integration are supplied by the above
source modules. -/
theorem euclideanFromActualOriginalBumps
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (source : ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V),
      Function.Injective x →
      ∃ (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0)),
        (∀ q i j, i ≠ j → 2*R q < dist (x i) (x j)) ∧
        (∀ q, ∫ y, ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
          infinitesimal G S ρ σ y u = 0)) : Euclidean o G := by
  apply euclideanFromOriginalAngularShell T S n h l
  intro ρ σ ne k x u hx
  obtain ⟨R,hp,hl,hsep,hw⟩ := source ρ σ ne k x u hx
  exact ⟨actualBumpPointWeights x R hp hl,
    fun q => actualBumpInfinitesimalIntegrable h S ρ σ x u R hp hl hsep q, hw⟩

/-- Every separated tuple admits an actual common radius sequence;
the empty and singleton word have no pair constraint. -/
theorem actualSeparatedRadiusSequence (x : Fin k → Space)
    (hx : Function.Injective x) :
    ∃ R : ℕ → ℝ, (∀ q,0<R q) ∧ Tendsto R atTop (𝓝 0) ∧
      ∀ q i j, i ≠ j → 2*R q < dist (x i) (x j) := by
  classical
  let P : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hbase : ∃ c : ℝ, 0<c ∧ ∀ i j, i ≠ j → 2*c < dist (x i) (x j) := by
    by_cases hP : P.Nonempty
    · obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image P
        (fun p => dist (x p.1) (x p.2)) hP
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hpos : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (fun h => hne (hx h))
      refine ⟨dist (x p.1) (x p.2)/4, by positivity, ?_⟩
      intro i j hij
      have hh := hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
      change dist (x p.1) (x p.2) ≤ dist (x i) (x j) at hh
      linarith
    · refine ⟨1,by norm_num,?_⟩
      intro i j hij
      exact (hP ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩).elim
  obtain ⟨c,hc,hs⟩ := hbase
  let R : ℕ → ℝ := fun q => c*(1/((q:ℝ)+1))
  refine ⟨R,fun q => by dsimp [R]; positivity, ?_, ?_⟩
  · simpa only [R,mul_zero] using
      (tendsto_const_nhds (x := c)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro q i j hij
    have hq : 1 ≤ (q:ℝ)+1 := by positivity
    have hr : R q ≤ c := by
      dsimp [R]
      rw [mul_one_div]
      exact div_le_self hc.le hq
    linarith [hs i j hij]

/-- Same exact target orbit receiver with no externally supplied
radius sequence. The actual original all-separated global angular
identity need only be instantiated at the constructed bump family. -/
theorem euclideanFromActualOriginalAllSeparated
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (source : ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V),
      Function.Injective x →
      ∀ (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0)),
        (∀ q i j, i ≠ j → 2*R q < dist (x i) (x j)) →
        ∀ q, ∫ y, ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
          infinitesimal G S ρ σ y u = 0) : Euclidean o G := by
  apply euclideanFromActualOriginalBumps h T S n l
  intro ρ σ ne k x u hx
  obtain ⟨R,hp,hl,hs⟩ := actualSeparatedRadiusSequence x hx
  exact ⟨R,hp,hl,hs,source ρ σ ne k x u hx R hp hl hs⟩

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualProductPointWeights
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualBumpPointWeights
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualBumpInfinitesimalIntegrable
#print axioms TargetReconstruction.Rotation.ActualOriginal.euclideanFromActualOriginalBumps
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualSeparatedRadiusSequence
#print axioms TargetReconstruction.Rotation.ActualOriginal.euclideanFromActualOriginalAllSeparated
