import TargetStressDecay.Calibrate

/-! Compare the exact little-o tests on the compression and on the original heat representatives. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem little_iff (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) (k : ℕ) :
    Tendsto (scaled (spectral U F) k) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun r => height F r * r^k) atTop (𝓝 0) := by
  constructor
  · intro t
    have z := height_mono (windows U) (fun i => coherent U sp g (h i))
    have l := long_of_short U sp g h (short_of_limit z t)
    exact ratio_limit (fun r _ => height_nonneg F r) l
      (fun _ _ u v => family_error U sp g h u v) t
  intro lim
  have z : Tendsto (fun E => Real.exp 2 * (height F (1/E) * (1/E)^k))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, one_div,mul_zero] using
      (lim.comp tendsto_inv_nhdsGT_zero).const_mul (Real.exp 2)
  refine squeeze_zero' ?_ ?_ z
  · filter_upwards [self_mem_nhdsWithin] with E p
    change 0 < E at p
    exact div_nonneg (height_nonneg _ _) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with E p
  change 0 < E at p
  exact (div_le_div_of_nonneg_right (finite_time U sp g h p) (by positivity : 0 ≤ E^k)).trans_eq
    (by rw [div_pow,one_pow];ring)

variable {η : Type*} [Fintype η] [Nonempty η]

theorem soft_iff (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i))
    {G : η → ℝ → Op} {a b u v W e : ℝ} {m N : ℕ}
    (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ord : 24 < N) (summ : 2*m < N) (d : 5 ≤ m)
    (w : 0 ≤ W) (growth : ∀ x, 0 < x → spectral U F x ≤ W * (1+x)^m)
    (res : Resolution (fun i => slice U (F i)) (height G) a b e)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction (band U) (spectral U F) (G i (E/2)) u v E L N) :
    Tendsto (scaled (spectral U F) 5) (𝓝[>] 0) (𝓝 0) ↔
      Calibrated (height F) (max a (2*b)) u v e W m := by
  have z := height_mono (windows U) (fun i => coherent U sp g (h i))
  constructor
  · intro t
    exact calibrated_of_limit he d (long_of_short U sp g h (short_of_limit z t))
      ((little_iff U sp g h 5).mp t)
  exact limit_of_calibrated (windows U) (fun x _ => height_nonneg _ x) z
    d w growth (fun _ p => finite_time U sp g h p) (ha.trans (le_max_left _ _))
    hu hv (split_low (resolve ha hb (fun x _ => height_nonneg G x) res)) ord summ loc

end
end TargetStressDecay

#print axioms TargetStressDecay.little_iff
#print axioms TargetStressDecay.soft_iff
