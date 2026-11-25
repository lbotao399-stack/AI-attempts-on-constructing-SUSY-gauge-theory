-- SPDX-License-Identifier: Apache-2.0
import OctoberGhostShellIntegral
import OctoberDeterminantChannels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set MeasureTheory YM YM.Stationary YM.Stationary.Audience
open scoped BigOperators Topology

def ghostSymbol (k : Gaia) : ℝ := ∑ i : Axis, (2-2*Real.cos (k i))
def masslessGhostJet (G : Gauge) (k : Gaia) : ℝ :=
  4*G.casimir*((-2)*(Real.sin (k 1))^2*Real.cos (k 0)/(ghostSymbol k)^3 +
    8*(Real.sin (k 1))^2*(Real.sin (k 0))^2/(ghostSymbol k)^4)
def continuumGhostJet (G : Gauge) (k : Gaia) : ℝ :=
  8*G.casimir*(-opJen (springAx 1) k 2+4*jetMix k 1 0)

private theorem sine_square_error (x : ℝ) : |(Real.sin x)^2-x^2| ≤ |x|^4/3 := by
  have sinle : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have diff : |Real.sin x - x| ≤ |x|^3/6 := by
    rw [abs_sub_comm]; exact Real.abs_sub_sin_le x
  have plus : |Real.sin x + x| ≤ 2*|x| :=
    (abs_add_le ..).trans ((add_le_add sinle (le_refl |x|)).trans_eq (two_mul _).symm)
  rw [show (Real.sin x)^2-x^2=(Real.sin x-x)*(Real.sin x+x) by ring,abs_mul]
  exact (mul_le_mul diff plus (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem cosine_symbol_error (x : ℝ) : |2-2*Real.cos x-x^2| ≤ |x|^4/12 := by
  have ident : 2-2*Real.cos x-x^2 =
      4*((Real.sin (x/2))^2-(x/2)^2) := by
    have angle := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at angle
    nlinarith only [angle,Real.sin_sq_add_cos_sq (x/2)]
  rw [ident,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  apply (mul_le_mul_of_nonneg_left (sine_square_error (x/2)) (by norm_num : (0:ℝ)≤4)).trans_eq
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  ring

private theorem symbol_error (k : Gaia) : |ghostSymbol k-‖k‖^2| ≤ ‖k‖^4/3 := by
  rw [ghostSymbol,← geode_sum k,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Axis, |2-2*Real.cos (k i)-(k i)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Axis, ‖k‖^4/12 := by
      apply Finset.sum_le_sum
      intro i _
      have coord : |k i| ≤ ‖k‖ := by
        change ‖exileE k i‖ ≤ flay (exileE k)
        exact (norm_le_pi_norm (exileE k) i).trans (orbit_at _)
      exact (cosine_symbol_error _).trans (by gcongr)
    _ = _ := by simp; ring

private theorem product_error (a A b B : ℝ) (aa : |a|≤1) (bb : |B|≤1) :
    |a*b-A*B| ≤ |b-B| + |a-A| := by
  rw [show a*b-A*B=a*(b-B)+(a-A)*B by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) aa)
    (mul_le_of_le_one_right (abs_nonneg _) bb)

/-- Quantitative lattice-to-continuum error of the transverse ghost bubble.
    This constant is uniform over angles down to the inner radius. -/
theorem massless_ghost_scalar_bound (G : Gauge) {k : Gaia} (positive : 0 < ‖k‖) (outer : ‖k‖ ≤ 1) :
    |masslessGhostJet G k-continuumGhostJet G k| ≤ 616*|G.casimir|/‖k‖^2 := by
  let r := ‖k‖
  let s := ghostSymbol k
  let w := r^2/s
  let a (i : Axis) := (k i)^2/r^2
  let p (i : Axis) := (Real.sin (k i))^2/r^2
  let c := Real.cos (k 0)
  have hr : 0<r := positive
  have r1 : r≤1 := outer
  have r2 : r^2≤1 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr r1),r1]
  have r4 : r^4≤r^2 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr r2)]
  have sym : |s-r^2|≤r^4/3 := symbol_error k
  have lower : r^2/2≤s := by nlinarith only [(abs_le.mp sym).1,r4,sq_nonneg r]
  have hs : 0<s := (by positivity : 0<r^2/2).trans_le lower
  have w0 : 0≤w := by dsimp [w]; positivity
  have w2 : w≤2 := (div_le_iff₀ hs).mpr (by linarith)
  have dw : |w-1|≤r^2 := by
    rw [show w-1=(r^2-s)/s by dsimp [w]; field_simp,abs_div,abs_of_pos hs,abs_sub_comm]
    apply (div_le_iff₀ hs).mpr
    have scale := mul_le_mul_of_nonneg_left lower (sq_nonneg r)
    nlinarith only [sym,scale,sq_nonneg (r^2)]
  have w3 : |w^3-1| ≤ 7*r^2 := by
    rw [show w^3-1=(w-1)*(w^2+w+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤w^2+w+1)]
    have u := pow_le_pow_left₀ w0 w2 2
    exact (mul_le_mul dw (by nlinarith only [u,w2] : w^2+w+1 ≤ 7) (by positivity) (sq_nonneg r)).trans_eq (mul_comm ..)
  have w4 : |w^4-1| ≤ 15*r^2 := by
    rw [show w^4-1=(w-1)*(w^3+w^2+w+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤w^3+w^2+w+1)]
    have u := pow_le_pow_left₀ w0 w2 2
    have v := pow_le_pow_left₀ w0 w2 3
    exact (mul_le_mul dw (by nlinarith only [u,v,w2] : w^3+w^2+w+1 ≤ 15) (by positivity) (sq_nonneg r)).trans_eq (mul_comm ..)
  have coord (i : Axis) : |k i|≤r := by
    change ‖exileE k i‖ ≤ flay (exileE k)
    exact (norm_le_pi_norm (exileE k) i).trans (orbit_at _)
  have ap (i : Axis) : |a i|≤1 ∧ |p i|≤1 ∧ |p i-a i|≤r^2 := by
    have ha : (k i)^2≤r^2 := (sq_le_sq.mpr ((coord i).trans_eq (abs_of_pos hr).symm))
    have hp : (Real.sin (k i))^2 ≤ r^2 := Real.sin_sq_le_sq.trans ha
    have h := (sine_square_error (k i)).trans (show |k i|^4/3 ≤ r^4/3 by gcongr; exact coord i)
    dsimp only [p,a]
    rw [abs_of_nonneg (by positivity : 0≤(k i)^2/r^2),abs_of_nonneg (by positivity : 0≤(Real.sin (k i))^2/r^2),
      ← sub_div,abs_div,abs_of_nonneg (sq_nonneg r)]
    refine ⟨(div_le_one (by positivity)).mpr ha,(div_le_one (by positivity)).mpr hp,
      (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith only [h,sq_nonneg (r^2)]
  have c1 : |c|≤1 := Real.abs_cos_le_one _
  have dc : |c-1|≤r^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    have base := Real.one_sub_sq_div_two_le_cos (x:=k 0)
    have axis := sq_le_sq.mpr ((coord 0).trans_eq (abs_of_pos hr).symm)
    change -(Real.cos (k 0)-1) ≤ _
    nlinarith only [base,axis,sq_nonneg r]
  have pc : |p 1*c|≤1 := by rw [abs_mul]; exact (mul_le_mul (ap 1).2.1 c1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have pp : |p 1*p 0|≤1 := by rw [abs_mul]; exact (mul_le_mul (ap 1).2.1 (ap 0).2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have first : |p 1*c*w^3-a 1|≤9*r^2 := by
    have h := product_error (p 1*c) (a 1) (w^3) 1 pc (by norm_num)
    have h' := product_error (p 1) (a 1) c 1 (ap 1).2.1 (by norm_num)
    simp only [mul_one] at h h'
    linarith only [h,h',dc,w3,(ap 1).2.2]
  have second : |p 1*p 0*w^4-a 1*a 0|≤17*r^2 := by
    have h := product_error (p 1*p 0) (a 1*a 0) (w^4) 1 pp (by norm_num)
    have h' := product_error (p 1) (a 1) (p 0) (a 0) (ap 1).2.1 (ap 0).1
    simp only [mul_one] at h
    linarith only [h,h',w4,(ap 1).2.2,(ap 0).2.2]
  have jet : masslessGhostJet G k-continuumGhostJet G k =
      (4*G.casimir/r^4)*(-2*(p 1*c*w^3-a 1)+8*(p 1*p 0*w^4-a 1*a 0)) := by
    unfold masslessGhostJet continuumGhostJet opJen jetMix
    rw [springTouch]
    change 4*G.casimir*(_/s^3+_/s^4)-8*G.casimir*(-((k 1)^2/r^(4+2))+4*((k 1)^2*(k 0)^2/r^8))=_
    dsimp only [a,p,c,w]
    field_simp [hr.ne',hs.ne']
    ring
  rw [jet,abs_mul]
  have add : |(-2)*(p 1*c*w^3-a 1)+8*(p 1*p 0*w^4-a 1*a 0)| ≤ 154*r^2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    norm_num
    linarith only [first,second]
  apply (mul_le_mul_of_nonneg_left add (abs_nonneg _)).trans_eq
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤4),abs_of_nonneg (by positivity : 0≤r^4)]
  change _=616*|G.casimir|/r^2
  field_simp
  ring

/-- The separately weighted continuum ghost in the original determinant sign
    on the shell with both endpoints. -/
theorem continuum_ghost_log_interval (G : Gauge) {r R : ℝ} (hr : 0 < r) (hrR : r≤R) (hR : R≤1) :
    cartWeight*(∫ x in orbShell r \ orbShell R, (1/2:ℝ)*continuumGhostJet G x) =
      -G.casimir/(24*Real.pi^2)*Real.log (R/r) := by
  have integ := (((joy_paid hr (springAx 1) 2).neg.add ((joy_meal hr 1 0).const_mul 4)).const_mul
    (8*G.casimir)).const_mul (1/2:ℝ)
  have sub : orbShell R⊆orbShell r := fun _ h=>⟨hrR.trans_lt h.1,h.2⟩
  have int : IntegrableOn (fun x : Gaia => (1/2:ℝ)*continuumGhostJet G x) (orbShell r) volume := integ
  have one (t : ℝ) (ht : 0<t) (hu : t≤1) :
      cartWeight*(∫ x in orbShell t,(1/2:ℝ)*continuumGhostJet G x) =
        -G.casimir/(24*Real.pi^2)*Real.log t⁻¹ := (logarithmic_channels (G:=G) ht hu).1
  rw [setIntegral_sdiff shell_meas int sub,mul_sub]
  rw [one r hr (hrR.trans hR),one R (hr.trans_le hrR) hR,
    Real.log_inv,Real.log_inv,Real.log_div (hr.trans_le hrR).ne' hr.ne']
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.massless_ghost_scalar_bound
#print axioms OctoberRecovery.Stationary.continuum_ghost_log_interval
