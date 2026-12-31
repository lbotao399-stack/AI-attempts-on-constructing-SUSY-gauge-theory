import ActualCalibrationBumps432
import ActualMassContact432

/-! Actual fixed geometry for Vacuum §6(19),(20): choose the
small fixed physical cell before q. The short profiles have
radius at most 17 a_q, and the mass detector is independently
one fixed normalized bump with a disjoint derivative shell. -/
namespace ChargeCalibration
open LatticeGap GoT Set Metric MeasureTheory
open scoped BigOperators
noncomputable section

theorem standard_zone_radius (p : CalibrationProfile) :
    standardZone p ⊆ closedBall (0:E4) 17 := by
  cases hp : p with
  | gp =>
    exact closedBall_subset_closedBall (by norm_num)
  | _ =>
    intro x hx
    have h := standardZone_to_center p (by simp [hp]) hx
    have ht := dist_triangle x calibrationCenter (0:E4)
    rw [dist_zero_right,calibrationCenter_norm] at ht
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp h])

theorem scaled_cell_radius (a : ℝ) (ha : 0<a) (p : CalibrationProfile) :
    tsupport ((scaledProfiles standardProfiles a ha).read a p) ⊆ closedBall (0:E4) (17*a) := by
  rw [scaledProfiles_read,scaleTest_support]
  intro x hx
  have hy := standard_zone_radius p (standard_zone_support p hx)
  rw [mem_closedBall,dist_zero_right] at hy ⊢
  change ‖a⁻¹ • x‖ ≤ 17 at hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)] at hy
  have h := mul_le_mul_of_nonneg_left hy ha.le
  rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at h
  simpa [mul_comm] using h

/-- Since a decreases strictly by the actual positive ratio L>1,
all q>s fit one predetermined ball of radius εℓ, once s is
chosen by the literal upper bound at s+1. -/
theorem actual_q_cell {a : ℕ → ℝ} {L ε ell : ℝ} (ha : ∀ q,0<a q)
    (hL : 1<L) (step : ∀ q,a q=L*a (q+1))
    (s q : ℕ) (hq : s<q) (hmargin : 17*a (s+1)<ε*ell)
    (p : CalibrationProfile) :
    tsupport ((scaledProfiles standardProfiles (a q) (ha q)).read (a q) p) ⊆
      ball (0:E4) (ε*ell) := by
  have hm : Antitone a := antitone_nat_of_succ_le (fun n => by
    rw [step n]
    nlinarith [ha (n+1)])
  exact (scaled_cell_radius (a q) (ha q) p).trans
    (closedBall_subset_ball ((mul_le_mul_of_nonneg_left (hm (by omega)) (by norm_num)).trans_lt hmargin))

/-- Exact fixed small-cell mass profile. Normalization is built
into the actual smooth compact bump, not estimated by Riemann sum. -/
def massG (a : ℝ) (ha : 0<a) : ContDiffBump (0:E4) :=
  ⟨a/2,a,by positivity,by linarith⟩
def massF (a : ℝ) (ha : 0<a) : ContDiffBump (0:E4) :=
  ⟨2*a,3*a,by positivity,by linarith⟩

def fixedMassProfiles (a : ℝ) (ha : 0<a) : CalibrationProfile→Test
  | .g => normalizedBumpTest (massG a ha)
  | .df μ => profile [μ] (plateauBumpTest (massF a ha))
  | _ => 0

theorem fixedMass_g_support (a : ℝ) (ha : 0<a) :
    tsupport (fixedMassProfiles a ha .g)=closedBall (0:E4) a :=
  normalizedBumpTest_support (massG a ha)

theorem fixedMass_df_support (a : ℝ) (ha : 0<a) (μ : Fin 4) :
    tsupport (fixedMassProfiles a ha (.df μ)) ⊆
      closedBall (0:E4) (3*a) ∩ (ball (0:E4) (2*a))ᶜ := by
  have h : (fixedMassProfiles a ha (.df μ) : E4 → ℂ) = _ :=
    funext (ordinary_profile_apply μ (plateauBumpTest (massF a ha)))
  rw [h]
  exact plateauDerivative_support (massF a ha) _

theorem fixedMass_separated (a : ℝ) (ha : 0<a) (μ : Fin 4) :
    Disjoint (tsupport (fixedMassProfiles a ha (.df μ)))
      (tsupport (fixedMassProfiles a ha .g)) := by
  rw [fixedMass_g_support]
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (fixedMass_df_support a ha μ hx).2
    (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by linarith)))

theorem fixedMass_g_integral_re (a : ℝ) (ha : 0<a) :
    (∫ x, (fixedMassProfiles a ha .g x).re)=1 :=
  normalizedBumpTest_integral (massG a ha)

def literalSmallCellMassTemplate (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ActualMassTemplate (16*P) :=
  fixedMassTemplate P hP (fixedMassProfiles a ha) (fixedMass_separated a ha)

end
end ChargeCalibration

#print axioms ChargeCalibration.scaled_cell_radius
#print axioms ChargeCalibration.actual_q_cell
#print axioms ChargeCalibration.fixedMass_separated
#print axioms ChargeCalibration.fixedMass_g_integral_re

namespace ChargeCalibration
open LatticeGap Set Metric
noncomputable section

/-- Actual level-s grid link plane k+1/2 remains a link plane
at every finer level because L is an odd integer. -/
theorem odd_ratio_link_plane (L : ℕ) (hL : Odd L) (d : ℕ) (k : ℤ) :
    ∃ j : ℤ, ((k:ℝ)+1/2)*(L:ℝ)^d=(j:ℝ)+1/2 := by
  have hd : Odd (L^d) := hL.pow
  obtain ⟨r,hr⟩ := hd
  refine ⟨k*(L^d:ℕ)+r,?_⟩
  push_cast
  have hh : (L:ℝ)^d=2*(r:ℝ)+1 := by exact_mod_cast hr
  rw [hh]
  ring

/-- The cell offset by half a mesh has lower and upper faces
−ell/2+a_s/2 and ell/2+a_s/2. With a_s≤ell/4, its interior
contains every coordinate of every point in the radius ell/4
ball with a uniform margin ell/8 from both faces. -/
theorem centered_link_cell_margin (ell a x : ℝ) (he : 0<ell) (ha : 0<a)
    (hmesh : a≤ell/4) (hx : |x|≤ell/4) :
    -ell/2+a/2+ell/8≤x ∧ x≤ell/2+a/2-ell/8 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  constructor <;> linarith

end
end ChargeCalibration

#print axioms ChargeCalibration.odd_ratio_link_plane
#print axioms ChargeCalibration.centered_link_cell_margin
