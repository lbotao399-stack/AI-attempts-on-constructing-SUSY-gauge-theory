import XuGap.WindowSum
import XuGap.SpatialSpectrum

/-!
# From fixed-shell mass estimates to all the vacuum tests

Every output window uses the given translation spectral measures of
the sectors. The input strictly improves a fixed annular difference
only on the projected column. The unprojected conclusion is for
the complete vector, including the light cone and arbitrarily small
transfers. Both chiralities can be included in one finite list.
-/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace XuGap

variable {Λ : Type*} {H : Λ → Type*}
    [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    {T : ∀ l, SpatialSpectrum (H l)} {K : ℝ}

theorem SpatialSpectrum.contract_of_univ {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (S : SpatialSpectrum Y)
    (unit : ∀ v, S.P univ v = v) {Z : Set (ℝ × Spatial)} (hz : MeasurableSet Z) :
    ‖S.P Z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  letI := S.finite x
  have h := measureReal_mono (μ := S.μ x) (subset_univ Z)
  rw [S.mass _ hz,S.mass _ MeasurableSet.univ,unit] at h
  rw [one_mul]
  exact le_of_sq_le_sq h (norm_nonneg _)

structure SpinColumn (T : ∀ l, SpatialSpectrum (H l)) where
  F : ∀ l, SpinTriple → ℝ → H l
  μ : Λ → Measure (ℝ × Spatial)
  i : SpinTriple
  adjoint : Bool
  C : ℝ
  r : ℝ
  growth : SpinVacuum μ C r F i adjoint
  measure : ∀ l b, 0 < b → (T l).μ (F l i b) = (μ l).restrict (futureCap b)

variable (X : SpinColumn T)

def SpinColumn.out (l : Λ) (b : ℝ) := X.F l X.i b

def SpinColumn.window (l : Λ) (b : ℝ) (n : ℕ) :=
  (T l).P (massSlice b n) (X.out l b)

theorem SpinColumn.from_windows (unit : ∀ l v, (T l).P univ v = v) (hk : 0 < K)
    (hw : ∀ n : ℕ, 0 < n → MeanSmall (fun l j =>
      ‖X.window l (K*trialEnergy j) n‖ / spinScale (K*trialEnergy j))) :
    MeanSmall (fun l j => ‖X.out l (K*trialEnergy j)‖ / spinScale (trialEnergy j)) := by
  refine X.growth.mean_of_window hk (fun l b n => (T l).P (massSlice b n))
    (fun l b n => (T l).contract_of_univ (unit l) (slice_measurable _ _)) ?_ ?_ hw
  · intro l b hb
    have e := (T l).mass _ MeasurableSet.univ (X.F l X.i b)
    rw [unit,X.measure l b hb,measureReal_restrict_apply_univ] at e
    exact e.symm
  intro l b n hb
  rw [← (T l).mass _ (slice_measurable b n),X.measure l b hb,
    measureReal_restrict_apply (slice_measurable b n),inter_comm]

/-- Quantitative low-transfer tail, qualitative bound on each fixed
difference. The initial plateau is the full mass-restricted column. -/
structure WindowShells (X : SpinColumn T) (K : ℝ) (n : ℕ) where
  read : ∀ l, ℕ → ℕ → H l
  start : ∀ᶠ j in atTop, ∀ l, read l j 0 = X.window l (K*trialEnergy j) n
  cost : ℝ
  tail : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ l, ‖read l j k‖ ≤
    (cost * (1/8:ℝ)^k) * spinScale (K*trialEnergy j)
  shell : ∀ k, MeanSmall (fun l j =>
    ‖read l j k - read l j (k+1)‖ / spinScale (K*trialEnergy j))

theorem SpinColumn.from_shells (unit : ∀ l v, (T l).P univ v = v) (hk : 0 < K)
    (blocks : ∀ n, 0 < n → WindowShells X K n) :
    MeanSmall (fun l j => ‖X.out l (K*trialEnergy j)‖ / spinScale (trialEnergy j)) := by
  have hp (j : ℕ) := spinScale_pos (mul_pos hk (trialEnergy_pos j))
  apply X.from_windows unit hk
  intro n hn
  let a := blocks n hn
  refine MeanSmall.compare (fun _ j => div_nonneg (norm_nonneg _) (hp j).le)
    (meanSmall_telescope a.read _ hp a.shell ?_) ?_
  · intro ε he
    have hl : Tendsto (fun k : ℕ => a.cost * (1/8:ℝ)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/8 by norm_num)
          (by norm_num)).const_mul a.cost
    obtain ⟨k,hk'⟩ := (hl.eventually (gt_mem_nhds he)).exists
    refine ⟨k,?_⟩
    filter_upwards [a.tail k] with j hj
    exact fun l => ((div_le_iff₀ (hp j)).mpr (hj l)).trans (le_of_lt hk')
  filter_upwards [a.start] with j hj
  exact fun l => le_of_eq (by rw [hj l])

variable {J : Type*} [Fintype J]

def columnTest (X : J → SpinColumn T) (k : ℕ) (l : Λ) (j : ℕ) :=
  ∑ i, ‖(X i).out l (((k:ℝ)+1)*trialEnergy j)‖ / spinScale (trialEnergy j)

theorem columnTest_small (X : J → SpinColumn T)
    (unit : ∀ l v, (T l).P univ v = v)
    (blocks : ∀ i (k n : ℕ), 0 < n → WindowShells (X i) ((k:ℝ)+1) n)
    (k : ℕ) : MeanSmall (columnTest X k) := by
  exact meanSmall_sum Finset.univ
    (fun i l j => ‖(X i).out l (((k:ℝ)+1)*trialEnergy j)‖ / spinScale (trialEnergy j))
    (fun i _ => (X i).from_shells unit (by positivity) (blocks i k))

#print axioms XuGap.SpatialSpectrum.contract_of_univ
#print axioms XuGap.SpinColumn.from_windows
#print axioms XuGap.SpinColumn.from_shells
#print axioms XuGap.columnTest_small
end XuGap
