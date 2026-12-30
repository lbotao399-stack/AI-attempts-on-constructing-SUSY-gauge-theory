import XuGap.ShellDerivative

/-!
# The plateau and telescoping shell on a bounded energy transfer

The support box is enclosed in a Euclidean ball of radius 4E.
Use the phase of each spectral step before taking the operator limit.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

def centerCut : ContDiffBump (0 : Momentum) := ⟨4,8,by norm_num,by norm_num⟩

def centerTest : CompactTransfer where
  f k := (centerCut k : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (centerCut.contDiff (n := ⊤))
  compact := centerCut.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

def centerRing : CompactTransfer where
  f k := centerTest.f k - centerTest.f ((4:ℝ) • k)
  smooth := centerTest.smooth.sub (centerTest.smooth.comp (contDiff_const_smul _))
  compact := by
    simp only [sub_eq_add_neg]
    exact centerTest.compact.add ((centerTest.compact.comp_smul
      (by norm_num : (4:ℝ) ≠ 0)).comp_left (g := Neg.neg) neg_zero)

theorem centerTest_one {k : Momentum} (hk : ‖k‖ ≤ 4) : centerTest.f k = 1 := by
  have h : centerCut k = 1 := centerCut.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hk)
  change (centerCut k : ℂ) = 1
  rw [h,Complex.ofReal_one]

theorem centerTest_zero {k : Momentum} (hk : 8 ≤ ‖k‖) : centerTest.f k = 0 := by
  have h : centerCut k = 0 := centerCut.zero_of_le_dist (by rw [dist_zero_right]; exact hk)
  change (centerCut k : ℂ) = 0
  rw [h,Complex.ofReal_zero]

theorem centerRing_zero : 0 ∉ tsupport centerRing.f := by
  intro h
  obtain ⟨k,hk,hd⟩ := Metric.mem_closure_iff.mp h 1 (by norm_num)
  rw [dist_zero_left] at hd
  have h4 : ‖(4:ℝ) • k‖ ≤ 4 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
    linarith
  exact hk (by change centerTest.f k - centerTest.f ((4:ℝ) • k) = 0
               rw [centerTest_one (by linarith : ‖k‖ ≤ 4),centerTest_one h4,sub_self])

theorem centerRing_bound {k : Momentum} (hk : centerRing.f k ≠ 0) : ‖k‖ ≤ 8 := by
  by_contra! h
  have h4 : 8 ≤ ‖(4:ℝ) • k‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
    linarith
  exact hk (by change centerTest.f k - centerTest.f ((4:ℝ) • k) = 0
               rw [centerTest_zero h.le,centerTest_zero h4,sub_self])

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : Momentum → Y}

structure TransferBand (E : ℝ) (A : Momentum → Y) where
  waves : FiniteWaves Momentum Y
  size : ∀ n i, ‖waves.freq n i‖ ≤ 4*E
  M : ℝ
  bounded : ∀ n x, ‖waves.eval n (fun k => offsetPhase k x)‖ ≤ M
  limit : ∀ x, Tendsto (fun n => waves.eval n (fun k => offsetPhase k x)) atTop (𝓝 (A x))
  shift : Momentum → Y →L[ℂ] Y
  norm : ∀ x, ‖shift x‖ ≤ 1
  cov : ∀ x y, shift x (A y) = A (x+y)

variable [CompleteSpace Y] (T : TransferBand E A)

theorem TransferBand.read (g : 𝓢(Momentum, ℂ)) (τ : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => g (τ⁻¹ • k))) atTop (𝓝 (shellRead g τ A)) := by
  have hc (k : Momentum) := (offsetPhase_smooth k).continuous.comp (shellShift_cont τ)
  have hi (k : Momentum) : Integrable (fun y => inverseKernel g y * offsetPhase k (shellShift τ y)) :=
    phase_times (inverseKernel g).integrable (hc k) (fun y => by
      simp [offsetPhase,Complex.norm_exp])
  have h := T.waves.test (φ := fun x k => offsetPhase k (shellShift τ x))
    (inverseKernel g).integrable hc hi (fun n x => T.bounded n _) (fun x => T.limit _)
  simp only [shellShift_phase] at h
  exact h

include T in
theorem TransferBand.plateau (he : 0 < E) :
    shellRead centerTest.test E A = A 0 := by
  refine tendsto_nhds_unique (T.read _ _) ((T.limit 0).congr' ?_)
  filter_upwards with n
  apply Finset.sum_congr rfl
  intro i _
  have h : ‖E⁻¹ • T.waves.freq n i‖ ≤ 4 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg he.le,inv_mul_eq_div,div_le_iff₀ he]
    exact T.size n i
  change offsetPhase _ 0 • _ = centerTest.f _ • _
  rw [centerTest_one h]
  simp [offsetPhase]

include T in
theorem TransferBand.step (τ : ℝ) :
    shellRead centerTest.test τ A - shellRead centerTest.test (τ/4) A =
      shellRead centerRing.test τ A := by
  refine tendsto_nhds_unique ((T.read _ _).sub (T.read _ _)) ((T.read _ _).congr' ?_)
  filter_upwards with n
  simp only [FiniteWaves.eval,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : (τ/4)⁻¹ = 4*τ⁻¹ := by rw [div_eq_mul_inv,mul_inv_rev,inv_inv]
  change (centerTest.f _ - centerTest.f ((4:ℝ) • _)) • _ = _
  rw [sub_smul,smul_smul,e]
  rfl

theorem TransferBand.translate (a : RegularBand A) (g : 𝓢(Momentum, ℂ)) (τ : ℝ)
    (x : Momentum) :
    shellRead g τ (fun y => A (x+y)) = T.shift x (shellRead g τ A) := by
  unfold shellRead
  rw [← (T.shift x).integral_comp_comm (a.integrable (inverseKernel g) τ)]
  simp only [map_smul,T.cov]

end XuGap
