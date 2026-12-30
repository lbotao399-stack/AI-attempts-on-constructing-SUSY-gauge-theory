import WilsonPatch.ScalarRemoval

/-!
# Removing the same event from both original integrals with uniform control of the quotient
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def excluded (b : Micro S) (s : Set (Config b.side)) :=
  ∫ U in s, b.vac.density U ∂linkMeasure b.side

def retained (b : Micro S) (f g : MagCoord → ℝ) (s : Set (Config b.side)) :=
  rawSource b f g sᶜ / (∫ U in sᶜ, pfDensity b U ∂linkMeasure b.side)

theorem outside_denominator (e : Even b.side) (m : MeasurableSet s) :
    (∫ U in sᶜ, pfDensity b U ∂linkMeasure b.side) =
      ((b.vac.integral - excluded b s:ℝ):ℂ) := by
  simp_rw [pf_density b e]
  rw [integral_complex_ofReal,setIntegral_compl m (density_integrable b.vac)]
  rfl

theorem removal_vacuum (e : Even b.side) (a : negligible p b s) (z : 0 < b.vac.integral) :
    0 ≤ excluded b s ∧ excluded b s ≤ exp (-(b.side:ℝ)^4)*b.vac.integral ∧
      0 < b.vac.integral - excluded b s := by
  have h (A) : ‖pfDensity b A‖ = b.vac.density A := by
    rw [pf_density b e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _)]
  have g : excluded b s ≤ exp (-(b.side:ℝ)^4)*b.vac.integral := by
    have t := a.1
    simp_rw [h] at t
    exact t
  exact ⟨integral_nonneg (density_nonneg _),g,sub_pos.mpr (g.trans_lt
    (mul_lt_of_lt_one_left z ((small_factor _).trans_lt (by norm_num))))⟩

theorem remove_sources (e : Even b.side) (m : MeasurableSet s) (a : negligible p b s)
    (z : 0 < b.vac.integral) (x : unitTest (testAt b.side f)) (y : unitTest (testAt b.side g)) :
    ‖retained b f g s - normalizedMass b f g‖ ≤ 2*exp (-(b.side:ℝ)^4) *
      (b.quotient (3^p.j) + ‖normalizedMass b f g‖) := by
  have d := removal_vacuum e a z
  have w : 0 ≤ b.quotient (3^p.j) :=
    div_nonneg (integral_nonneg (density_nonneg _)) z.le
  have u : ‖rawSource b f g s‖ ≤ exp (-(b.side:ℝ)^4) *
      (b.vac.integral * b.quotient (3^p.j)) := by
    rw [Micro.quotient,mul_div_cancel₀ _ z.ne']
    exact (norm_integral_le_integral_norm _).trans (a.2 _ _ x y)
  have t := ratio_change z d.1 d.2.1 (small_factor _) (Real.exp_pos _).le w
    (y:=rawSource b f g sᶜ) u
  have c : rawSource b f g s + rawSource b f g sᶜ =
      ∫ U, sourceDensity b (testAt b.side f) (testAt b.side g) U ∂linkMeasure b.side :=
    integral_add_compl m (source_integrable b e f g)
  rw [c] at t
  rw [retained,outside_denominator e m,normalizedMass,(pf_integrable b e).2]
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.excluded
#print axioms XuGap.MagneticGrid.WilsonPatch.retained
#print axioms XuGap.MagneticGrid.WilsonPatch.outside_denominator
#print axioms XuGap.MagneticGrid.WilsonPatch.removal_vacuum
#print axioms XuGap.MagneticGrid.WilsonPatch.remove_sources

end XuGap.MagneticGrid.WilsonPatch
