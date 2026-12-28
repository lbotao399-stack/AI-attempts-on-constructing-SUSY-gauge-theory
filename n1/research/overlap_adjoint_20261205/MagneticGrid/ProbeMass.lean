import Saturation

/-!
# The physical weights of the two profiles

The mass is integrated in the unit cube and multiplied by two
powers of the four-volume. The finite values are restrictions
of these same functions to the physical grid.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory Real Set
open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.ActualFiniteSU2OverlapU01 (Site)

def unitProbe (K : ℕ) (r : ℝ) (y : MagCoord) : ℝ :=
  profile (y 0 * K * (2*π) + r)

def unitSite {n : ℕ} (x : Site n) : MagCoord :=
  ![(x.1.val:ℝ)/n,(x.2.1.val:ℝ)/n,(x.2.2.1.val:ℝ)/n,(x.2.2.2.val:ℝ)/n]

theorem at_site {n : ℕ} (x : Site n) (r : ℝ) (K : ℕ) :
    gridProbe n r K x = unitProbe K r (unitSite x) := by
  unfold gridProbe gridAngle unitProbe
  congr 2
  change (x.1.val:ℝ) * K * (2*π) / n = (x.1.val:ℝ)/n * K * (2*π)
  ring

theorem unit_continuous (K : ℕ) (r : ℝ) : Continuous (unitProbe K r) := by
  exact profile_smooth.continuous.comp
    ((((continuous_apply 0).mul continuous_const).mul continuous_const).add continuous_const)

def total (K : ℕ) (r : ℝ) : ℝ := ∫ y in Icc (0:MagCoord) 1, unitProbe K r y

theorem total_positive (K : ℕ) (r t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hp : unitProbe K r (fun _ => t) = 1) : 0 < total K r := by
  have h := unit_continuous K r
  have i : IntegrableOn (unitProbe K r) (Icc (0:MagCoord) 1) :=
    h.continuousOn.integrableOn_compact isCompact_Icc
  have b : 0 ≤ unitProbe K r := fun _ => (profile_unit _).1
  apply (integral_pos_iff_support_of_nonneg b i).mpr
  let s : Set MagCoord := univ.pi (fun _ => Ioo (0:ℝ) 1)
  have ho : IsOpen s := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have ha : s ⊆ Icc (0:MagCoord) 1 := by
    intro x hx
    exact ⟨fun j => (hx j (mem_univ _)).1.le,fun j => (hx j (mem_univ _)).2.le⟩
  rw [Measure.restrict_apply h.isOpen_support.measurableSet]
  exact lt_of_lt_of_le ((h.isOpen_support.inter ho).measure_pos volume
    ⟨fun _ => t,show unitProbe K r _ ≠ 0 from hp.trans_ne one_ne_zero,fun _ _ => ht⟩)
    (measure_mono (inter_subset_inter_right _ ha))

def profiles (S : MagneticScales) (K : ℕ) : ℝ :=
  S.period^8 * total K 0 * total K π

theorem profiles_positive (S : MagneticScales) {K : ℕ} (hk : 0 < K) : 0 < profiles S K := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have t (m : ℝ) (hm : 1 < m) : 1 / (m*K) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have a := total_positive K 0 _ (t 6 (by norm_num)) (by
    unfold unitProbe profile
    rw [show (1/(6*(K:ℝ)))*K*(2*π)+0 = π/3 by field_simp; ring,Real.cos_pi_div_three]
    exact Real.smoothTransition.one_of_one_le (by norm_num))
  have b := total_positive K π _ (t 2 (by norm_num)) (by
    unfold unitProbe profile
    rw [show (1/(2*(K:ℝ)))*K*(2*π)+π = 2*π by field_simp; ring,Real.cos_two_pi]
    exact Real.smoothTransition.one_of_one_le (by norm_num))
  exact mul_pos (mul_pos (pow_pos S.period_pos _) a) b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.at_site
#print axioms XuGap.MagneticGrid.unit_continuous
#print axioms XuGap.MagneticGrid.total_positive
#print axioms XuGap.MagneticGrid.profiles_positive
