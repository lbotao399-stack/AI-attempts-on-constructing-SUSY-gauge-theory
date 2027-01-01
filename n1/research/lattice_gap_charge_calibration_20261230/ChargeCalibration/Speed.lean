import LatticeDag.Split.Partition

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

variable {fam : CouplingFamily} {S : Disk fam} {δ : ℝ}

theorem on_disk (S : Disk fam) (hδ : δ ∈ fam.I) :
    (δ : ℂ) ∈ Metric.ball (0 : ℂ) S.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (S.lo.trans hδ.1)]
  linarith [hδ.2, S.hi, S.pos]

noncomputable def speed (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :=
  deriv (fun t => (fam.tr t).β i N) δ

theorem speed_derivative (h : CouplingRate S) (hδ : δ ∈ Ioo fam.lo fam.hi) (i N : ℕ) :
    HasDerivAt (fun t => (fam.tr t).β i N) (speed fam δ i N) δ := by
  obtain ⟨_, b⟩ := h
  have hm := on_disk S (Ioo_subset_Icc_self hδ)
  have hd := ((b i N).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex
  have hsame : (fun t => (fam.tr t).β i N) =ᶠ[𝓝 δ] (fun t : ℝ => (S.b i N t).re) := by
    filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
    rw [S.b_eq i N t ht, Complex.ofReal_re]
  exact (hd.congr_of_eventuallyEq hsame).differentiableAt.hasDerivAt

/-- Only a right-hand slope is needed in the interior. In particular we
do not pass through Model.Good, which already requires energy growth. -/
theorem speed_floor (h : CouplingRate S) :
    ∃ b > 0, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ i N, b ≤ speed fam δ i N := by
  obtain ⟨b,hb,_,hr⟩ := fam.rate
  refine ⟨b, hb, ?_⟩
  intro δ hδ i N
  have hd := hasDerivAt_iff_tendsto_slope.mp (speed_derivative h hδ i N)
  apply ge_of_tendsto (hd.mono_left (nhdsGT_le_nhdsNE δ))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds hδ.1 hδ.2)] with y hy hyI
  have hlt : δ < y := hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)]
  exact (hr i N δ (Ioo_subset_Icc_self hδ) y hyI hlt.le).1

end ChargeCalibration

#print axioms ChargeCalibration.on_disk
#print axioms ChargeCalibration.speed_derivative
#print axioms ChargeCalibration.speed_floor
