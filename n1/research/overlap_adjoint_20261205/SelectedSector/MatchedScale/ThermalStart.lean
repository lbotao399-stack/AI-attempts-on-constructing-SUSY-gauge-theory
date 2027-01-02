import LatticeDag.Split.Lattice

/-! At a single coupling in each starting box, take the twisted
lower bound through the asymptotic comparison. Strict positivity of
the original AP denominator pays the finitely many omitted cutoffs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

variable {fam : CouplingFamily} {S : Disk fam} {k K : ℕ}

theorem thermal_start (twist : TwistBound S) (small : SmallBoxes S k) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ i < k, ∀ N,
      Real.exp (-A * S.L i ^ 4) ≤ ‖S.F i N fam.lo‖ := by
  obtain ⟨B,hB⟩ := small
  have hl : fam.lo ∈ fam.I := ⟨le_rfl,fam.lt.le⟩
  apply eventually_atTop.mp
  change ∀ᶠ A : ℝ in atTop, ∀ i ∈ Iio k, ∀ N, Real.exp (-A * S.L i ^ 4) ≤ ‖S.F i N fam.lo‖
  apply (eventually_all_finite (finite_Iio k)).mpr
  intro i hi
  have pos : 0 < S.L i ^ 4 := pow_pos (side_pos _ i) _
  have decay : Tendsto (fun A : ℝ => Real.exp (-A * S.L i ^ 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const pos)
  have he := half_pos (Real.exp_pos (-B))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (twist i fam.lo hl _ he)
  have early : ∀ᶠ A : ℝ in atTop, ∀ N ∈ Iio n, Real.exp (-A * S.L i ^ 4) ≤ ‖S.F i N fam.lo‖ := by
    apply (eventually_all_finite (finite_Iio n)).mpr
    intro N _
    apply decay.eventually (ge_mem_nhds ?_)
    rw [S.F_eq _ _ _ hl,Complex.norm_real,Real.norm_eq_abs]
    exact abs_pos.mpr (mul_pos (Real.exp_pos _) (ZA_eq fam _ _ _).1).ne'
  filter_upwards [early,decay.eventually (ge_mem_nhds he)] with A ha hb
  intro N
  rcases lt_or_ge N n with h|h
  · exact ha N h
  · rw [S.F_eq _ _ _ hl,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    change Real.exp (-A * S.L i ^ 4) ≤ Real.exp (-B)/2 at hb
    linarith only [hb,hn N h,hB i hi N _ hl]

#print axioms XuGap.SelectedSector.thermal_start
end XuGap.SelectedSector
