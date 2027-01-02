import SeedJets.Noise

/-! The two actual partition factors have unit value price. Only derivatives use the fixed radial bound and the scaled four-component motion. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open Filter Topology MeasureTheory WickJets
open FrozenLog (Profile)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B t c : ℝ}
variable (χ : Profile) {U : SU2}

def factor (large : Bool) (b r : ℝ) : ℂ :=
  if large then 1 - (TreeSlice.small χ b r : ℂ) else (TreeSlice.small χ b r : ℂ)

theorem factor_unit (large : Bool) (b r : ℝ) : ‖factor χ large b r‖ ≤ 1 := by
  have hn : 0 ≤ TreeSlice.small χ b r := χ.nonneg _
  have hp : TreeSlice.small χ b r ≤ 1 := χ.one _
  unfold factor
  split
  · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact hp

theorem factor_small {b r : ℝ} (hb : 0 < b) (h : factor χ false b r ≠ 0) : r < 2*b := by
  apply TreeSlice.outside χ hb
  intro e
  apply h
  simp [factor,e]

theorem factor_large {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (h : factor χ true b r ≠ 0) : b < r := by
  apply TreeSlice.inside χ hb hr
  intro e
  apply h
  simp only [factor,if_true,← Complex.ofReal_one,← Complex.ofReal_sub,e,Complex.ofReal_zero]

def noiseCap (N : ℕ) (hc : 0 < c) :=
  (finite_cap (radial_smooth χ c) (radial_compact χ hc) N).choose

theorem noise_le (N : ℕ) (hc : 0 < c) : 1 ≤ noiseCap χ N hc :=
  (finite_cap (radial_smooth χ c) (radial_compact χ hc) N).choose_spec.1

theorem noise_price (hc : 0 < c) (ht : 0 < t) (hd : 0 ≤ D) (large : Bool) (V : E → SU2)
    (s : HeldChart.speed N u t D (fun w => four (V w))) :
    priced N u (ProtectedIntegral.charge N D (noiseCap χ N hc)) 1
      (fun w => factor χ large (c*t) (chord (V w))) := by
  have hb := zero_le_one.trans (noise_le χ N hc)
  have q := FrozenLog.compose (FrozenLog.unscale ht s) le_rfl hd (radial_smooth χ c) hb
    (fun k hk => (finite_cap (radial_smooth χ c) (radial_compact χ hc) N).choose_spec.2 k hk _)
  have p : priced N u D ((N.factorial:ℝ)*noiseCap χ N hc)
      (fun w => (TreeSlice.small χ (c*t) (chord (V w)):ℂ)) := by
    simp_rw [← literal]
    exact KernelJets.toComplex u q
  have d : D ≤ ProtectedIntegral.charge N D (noiseCap χ N hc) :=
    le_mul_of_one_le_right hd (le_add_of_nonneg_right (by positivity))
  cases large with
  | false =>
    refine p.shrink (factor_unit χ false _ _) hd d ?_
    rw [ProtectedIntegral.charge,mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd
  | true =>
    have a := (priced.const N u hd 1).sub p
    refine a.shrink (factor_unit χ true _ _) hd d ?_
    rw [norm_one,ProtectedIntegral.charge,mul_one]

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.factor
#print axioms XuGap.SeedJets.factor_unit
#print axioms XuGap.SeedJets.factor_small
#print axioms XuGap.SeedJets.factor_large
#print axioms XuGap.SeedJets.noiseCap
#print axioms XuGap.SeedJets.noise_le
#print axioms XuGap.SeedJets.noise_price
