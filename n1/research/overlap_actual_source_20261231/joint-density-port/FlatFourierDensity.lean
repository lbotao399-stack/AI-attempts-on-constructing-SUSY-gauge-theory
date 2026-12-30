import TorusReconstruction
import HalfDensity

/-! Exact Schwartz-topology strengthening of the already proved Step16
cutoff torus Fourier expansion. All terms have one fixed compact support.
No Fourier inversion/cutoff estimates are reproved. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap ContDiff BigOperators
open Filter Set Step18.Canonical Step16Joint
namespace Step17Prep.JointDensity.Port

abbrev FlatTest (d : ℕ) := 𝓢(Fin d → ℝ,ℂ)

/-- Every cutoff Fourier mode has genuine smooth compact support. -/
theorem mode_compact {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (n : Fin d→ℤ) :
    HasCompactSupport (cutoffMode d a δ n) :=
  (jointCutoff_compact a δ hδ).mul_right

theorem mode_smooth {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (n : Fin d→ℤ) :
    ContDiff ℝ ∞ (cutoffMode d a δ n) := by
  rw [contDiff_infty]
  exact fun m => cutoffMode_smooth (r:=m) a δ n

/-- Literal cutoff Fourier mode as a joint Schwartz test. -/
def modeTest {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (n : Fin d→ℤ) : FlatTest d :=
  (mode_compact a δ hδ n).toSchwartzMap (mode_smooth a δ n)

@[simp] theorem modeTest_apply {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (n : Fin d→ℤ) (x : Fin d→ℝ) :
    modeTest a δ hδ n x=cutoffMode d a δ n x := rfl

theorem cube_closed {d : ℕ} (a : Fin d→ℝ) : IsClosed (closedCube d a) := by
  have he : closedCube d a = ⋂ i, (fun x : Fin d→ℝ => x i) ⁻¹' Icc (a i) (a i+1) := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun i=>hx i (mem_univ i))
    · intro hx i hi
      exact mem_iInter.mp hx i
  rw [he]
  exact isClosed_iInter (fun i => isClosed_Icc.preimage (continuous_apply i))

theorem mode_support {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (n : Fin d→ℤ) :
    tsupport (modeTest a δ hδ n) ⊆ closedCube d a := by
  apply closure_minimal _ (cube_closed a)
  intro x hx
  by_contra h
  exact hx (by simp [modeTest_apply,cutoffMode,jointCutoff_zero_outside a δ hδ x h])

/-- The finite Fourier synthesis is a literal finite Schwartz sum. -/
def partialModes {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (f : FlatTest d)
    (t : Finset (Fin d→ℤ)) : FlatTest d :=
  ∑ n ∈ t, cubeCoeff d a n f • modeTest a δ hδ n

@[simp] theorem partialModes_apply {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (f : FlatTest d)
    (t : Finset (Fin d→ℤ)) (x : Fin d→ℝ) :
    partialModes a δ hδ f t x = ∑ n ∈ t,cubeCoeff d a n f * cutoffMode d a δ n x := by
  simp [partialModes,smul_eq_mul]

/-- All finite partial sums and their difference from a cell-supported
original test vanish outside the SAME fixed closed cube. -/
theorem partial_error_support {d : ℕ} (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ) (f : FlatTest d)
    (hs : tsupport f ⊆ openCube d a) (t : Finset (Fin d→ℤ)) :
    tsupport (partialModes a δ hδ f t-f) ⊆ closedCube d a := by
  apply closure_minimal _ (cube_closed a)
  intro x hx
  by_contra h
  have hz : f x=0 := by
    apply Function.notMem_support.mp
    intro hmem
    apply h
    intro i hi
    exact ⟨(hs (subset_tsupport f hmem) i hi).1.le,(hs (subset_tsupport f hmem) i hi).2.le⟩
  apply hx
  simp [partialModes_apply,hz,cutoffMode,jointCutoff_zero_outside a δ hδ x h]

/-- Uniform finite-order derivative convergence proved by Step16 implies
Schwartz convergence, because all partial-sum errors have one compact support.
The weight is bounded on that support, and derivatives vanish off it. -/
theorem partialModes_tendsto {d : ℕ} (a : Fin (d+1)→ℝ) (δ : ℝ) (hδ : 0<δ)
    (f : FlatTest (d+1)) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCube (d+1) a)
    (hh : ∀x∈Function.support f,∀i,a i+δ≤x i ∧ x i≤a i+1-δ) :
    Tendsto (partialModes a δ hδ f) atTop (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ (Fin (d+1)→ℝ) ℂ).tendsto_nhds _ _).mpr
  rintro ⟨r,m⟩ ε hε
  obtain ⟨B,hB⟩ := (compact_closedCube a).isBounded.exists_norm_le
  let W : ℝ := max 1 B
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η : ℝ := ε/(2*W^r)
  have hη : 0 < η := by dsimp [η]; positivity
  have hjet := cutoffFourier_uniform_jets a δ hδ f m
    (f.smooth ((m+(d+1)+2:ℕ))) hc hs hh m le_rfl
  rw [Metric.tendstoUniformly_iff] at hjet
  filter_upwards [hjet η hη] with t ht
  change SchwartzMap.seminorm ℂ r m (partialModes a δ hδ f t - f) < ε
  have hε2 : 0≤ε/2 := by positivity
  apply lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ r m _ hε2 ?_) (by linarith)
  intro x
  by_cases hx : x ∈ closedCube (d+1) a
  · have hn : ‖x‖ ≤ W := (hB x hx).trans (le_max_right _ _)
    have heq : (⇑(partialModes a δ hδ f t) : (Fin (d+1)→ℝ)→ℂ) =
        fun y=> ∑ n ∈ t, cubeCoeff (d+1) a n f * cutoffMode (d+1) a δ n y := funext (partialModes_apply a δ hδ f t)
    have hderiv : iteratedFDeriv ℝ m (⇑(partialModes a δ hδ f t-f)) x =
        iteratedFDeriv ℝ m (⇑(partialModes a δ hδ f t)) x - iteratedFDeriv ℝ m (⇑f) x := by
      exact iteratedFDeriv_sub_apply ((partialModes a δ hδ f t).smooth m).contDiffAt (f.smooth m).contDiffAt
    rw [hderiv,heq]
    have hd := ht x
    rw [dist_comm,dist_eq_norm] at hd
    calc
      _ ≤ W^r*η := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _) hd.le (norm_nonneg _) (pow_nonneg hW.le _)
      _ = ε/2 := by dsimp [η]; field_simp
  · have hz : iteratedFDeriv ℝ m (⇑(partialModes a δ hδ f t-f)) x=0 := by
      by_contra hn
      exact hx (partial_error_support a δ hδ f hs t (support_iteratedFDeriv_subset m hn))
    rw [hz,norm_zero,mul_zero]
    exact hε2

#print axioms modeTest
#print axioms mode_support
#print axioms partial_error_support
#print axioms partialModes_tendsto
end Step17Prep.JointDensity.Port
