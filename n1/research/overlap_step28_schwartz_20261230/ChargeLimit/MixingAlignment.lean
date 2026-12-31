import ChargeLimit.MixingClassify

/-! A fitted current with a finite physical ratio inherits all fixed two-point column calibrations. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

lemma split_sample (h : Cube.Calibration L G) (hl : L.Scaling) (u v : Factors)
    (μ α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (n : ℕ) (g : 𝓢(Points (k+1),ℂ)) :
    sampled L (insertWeights L (family L G u v) μ α j l) n g =
      u α n * sampled L (insertWeights L (Cube.family L G 1 0) μ α j l) n g +
      v α n * sampled L (insertWeights L (Cube.family L G 0 1) μ α j l) n g := by
  simp only [sampled,weigh_eq,insert_split h hl.cutoff,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fixed (h : Cube.Calibration L G) (hl : L.Scaling) (ht : ConvergesAt L D 2)
    {u v : Factors} (hu : ∀ α : Component, Tendsto (u α.val) atTop (𝓝 z))
    (hv : ∀ α : Component, Tendsto (v α.val) atTop (𝓝 y)) :
    ComparePairs L (family L G u v) z y := by
  intro α b
  apply (compared_iff ht).mpr
  intro μ g hg
  simp_rw [split_sample h hl,Clover.split_test D z y]
  exact ((hu α).mul ((compared_iff ht).mp (h.first α b) μ g hg)).add
    ((hv α).mul ((compared_iff ht).mp (h.second α b) μ g hg))

theorem calibrated (h : Cube.Calibration L G) (hl : L.Scaling) (ht : ConvergesAt L D 2)
    {a : Runs} (ha : Valid a)
    (hv : ∀ α : Component, Tendsto (ratio G a α.val) atTop (𝓝 y)) :
    ComparePairs L (fitted L G a) 1 y := by
  have he := fixed h hl ht (u:=1) (z:=1) (fun _ => tendsto_const_nhds) hv
  intro α b
  apply (compared_iff ht).mpr
  intro μ g hg
  apply ((compared_iff ht).mp (he α b) μ g hg).congr'
  filter_upwards [ha.eventual h] with n hn
  simp only [sampled,weigh_eq,insertWeights,hn]

end ChargeLimit.Mixing
