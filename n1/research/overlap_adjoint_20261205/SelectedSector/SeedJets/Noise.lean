import SeedJets.Compact

/-! Write the actual chord square using four real fundamental entries. This differentiates the partition on the minimizing branch even when the chord is zero. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open Filter Topology MeasureTheory WickJets
open FrozenLog (Profile)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B t c : ℝ}
variable (χ : Profile) {U : SU2}

def four (U : SU2) : Fin 4 → ℝ :=
  ![(fundamental U 0 0).re - 1, (fundamental U 0 0).im,
    (fundamental U 0 1).re, (fundamental U 0 1).im]

theorem four_square (U : SU2) : ∑ i, (four U i)^2 = chord U ^ 2 := by
  rw [chord_sq]
  simp [four,Fin.sum_univ_succ]
  linarith only [physicalUnitNorm U]

def radial (c : ℝ) (v : Fin 4 → ℝ) : ℝ := χ.χ ((∑ i, (v i)^2)/c^2)

theorem radial_smooth (c : ℝ) : ContDiff ℝ ∞ (radial χ c) :=
  χ.smooth.comp ((ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)).div_const (c^2))

theorem radial_compact (hc : 0 < c) : HasCompactSupport (radial χ c) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) (2*c))
  intro v h
  apply χ.zero
  rw [le_div_iff₀ (by positivity)]
  by_contra! ht
  apply h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have a := Finset.single_le_sum (s := Finset.univ) (f := fun j => (v j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith only [a,ht,sq_abs (v i),hc,abs_nonneg (v i)]

theorem literal (c t : ℝ) (U : SU2) :
    radial χ c (t⁻¹ • four U) = TreeSlice.small χ (c*t) (chord U) := by
  unfold radial TreeSlice.small
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,four_square,
    inv_pow,div_eq_mul_inv,mul_inv]
  ring_nf

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.four
#print axioms XuGap.SeedJets.four_square
#print axioms XuGap.SeedJets.radial
#print axioms XuGap.SeedJets.radial_smooth
#print axioms XuGap.SeedJets.radial_compact
#print axioms XuGap.SeedJets.literal
