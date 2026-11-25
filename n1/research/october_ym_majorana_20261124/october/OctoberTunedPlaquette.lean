-- SPDX-License-Identifier: Apache-2.0
import OctoberPlaquettePressure
import OctoberShootingOrder
import YM.Push.RELAY_MARK.Cutoff

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.RG YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open YM.Push.Corrected MeasureTheory Filter
open scoped Topology

/-- Uniform bare-coupling and volume growth along any sequence of successful trials. -/
theorem tuned_wilson_geometry {G : Gauge} {R : Run G} (T : Campaign R)
    (N p : ℕ → ℕ) (Z : ∀ q, Muse.Contest (N q) (p q) T.L) (hN : Tendsto N atTop atTop) :
    let n := fun q => R.family.S.side (N q) (p q)
    let β := fun q => ((Z q).trail (N q)).beta
    Tendsto β atTop atTop ∧ Tendsto (fun q => (n q).val) atTop atTop ∧
      Tendsto (fun q => Real.log (β q)/((n q).val:ℝ)^4) atTop (𝓝 0) := by
  intro n β
  let S := R.family.S
  let v := fun q => ((n q).val:ℝ)
  let b := R.alloy.B.a.clock.bar
  let c := G.slopeConstant
  have cpos : 0<c := Gauge.slopeConstant_pos T.gains.SimpleR
  have bounds (q) : (b+c*S.scale (N q))/2 ≤ β q ∧ β q ≤ 2*(b+c*S.scale (N q)) :=
    (Z q).contour (N q) le_rfl
  have grows : Tendsto (fun q => S.scale (N q)) atTop atTop := S.divergent.comp hN
  have large : Tendsto β atTop atTop := by
    apply tendsto_atTop_mono (fun q => (bounds q).1)
    exact ((tendsto_const_nhds (x:=b)).add_atTop (grows.const_mul_atTop cpos)).atTop_div_const (by norm_num)
  have sides : Tendsto (fun q => (n q).val) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hN.eventually (Push.Mark.lengths S k)] with q hq using hq (p q)
  have vol : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.comp sides
  have vol4 : Tendsto (fun q => (v q)^4) atTop atTop := (tendsto_pow_atTop (n:=4) (by decide)).comp vol
  have divV : Tendsto (fun q => (v q)/(v q)^4) atTop (𝓝 0) := by
    have limit := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n:=3) (by decide)).comp vol)
    apply limit.congr'
    filter_upwards [vol.eventually_gt_atTop 0] with q hq
    change ((v q)^3)⁻¹ = (v q)/(v q)^4
    field_simp
  have reach (q) : S.scale (N q) ≤ v q := by
    have hp : 1 ≤ (S.period (p q)).val := (S.period _).property
    have hd : 0 < ((S.denominator (N q)).val : ℝ) := by exact_mod_cast (S.denominator _).property
    calc
      S.scale (N q) = Real.log ((S.denominator (N q)).val : ℝ) := by simp [Schedule.scale,Schedule.a]
      _ ≤ (S.denominator (N q)).val := (Real.log_le_sub_one_of_pos hd).trans (by linarith)
      _ ≤ v q := by
        change _ ≤ (((S.period (p q))*(S.denominator (N q)) : Side).val:ℝ)
        rw [PNat.mul_coe,Nat.cast_mul]
        exact le_mul_of_one_le_left hd.le (by exact_mod_cast hp)
  have ratio : Tendsto (fun q => Real.log (β q)/(v q)^4) atTop (𝓝 0) := by
    have top := ((vol4.const_div_atTop (2*b)).add (divV.const_mul (2*c)))
    rw [mul_zero,add_zero] at top
    apply squeeze_zero' _ _ top
    · filter_upwards [large.eventually_ge_atTop 1] with q hq
      exact div_nonneg (Real.log_nonneg hq) (by positivity)
    filter_upwards [large.eventually_gt_atTop 0] with q hq
    have up : Real.log (β q) ≤ 2*b+2*c*v q := by
      linarith only [Real.log_le_sub_one_of_pos hq,(bounds q).2,mul_le_mul_of_nonneg_left (reach q) cpos.le]
    calc
      _ ≤ (2*b+2*c*v q)/(v q)^4 := div_le_div_of_nonneg_right up (by positivity)
      _ = _ := by ring
  exact ⟨large,sides,ratio⟩

/-- Every successful trial, even with varying target, physical period, and
    plaquette, has an eventually bounded coupling-scaled mean and a flat
    unscaled plaquette at its actual finest cutoff. -/
theorem tuned_wilson_plaquette {G : Gauge} {R : Run G} (T : Campaign R)
    (N p : ℕ → ℕ) (Z : ∀ q, Muse.Contest (N q) (p q) T.L)
    (P : ∀ q, Face (Per (R.family.S.side (N q) (p q)))) (hN : Tendsto N atTop atTop) :
    let n := fun q => R.family.S.side (N q) (p q)
    let β := fun q => ((Z q).trail (N q)).beta
    let mean := fun q => ∫ U, G.price (faceValue U (P q)) ∂law G (n q) (β q)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, β q * mean q ≤ 2+Real.log (multiplier G (1/4))+ε) ∧
      Tendsto mean atTop (𝓝 0) := by
  intro n β mean
  let v := fun q => ((n q).val:ℝ)
  obtain ⟨large,sides,ratio⟩ := tuned_wilson_geometry T N p Z hN
  have vol : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.comp sides
  have vol4 : Tendsto (fun q => (v q)^4) atTop atTop := (tendsto_pow_atTop (n:=4) (by decide)).comp vol
  obtain ⟨a,_,_,bound⟩ := wilson_plaquette_pressure G
  have error : Tendsto (fun q => (-4*Real.log a+2*(G.lieDim:ℝ)*Real.log (β q))/(3*(v q)^4))
      atTop (𝓝 0) := by
    have small := ((vol4.const_div_atTop (-4*Real.log a)).add (ratio.const_mul (2*(G.lieDim:ℝ)))).div_const 3
    rw [mul_zero,add_zero,zero_div] at small
    apply small.congr
    intro q
    have pos : 0<v q := by
      change 0<((n q).val:ℝ)
      exact_mod_cast (n q).property
    field_simp [pos.ne']; ring
  have scaled (ε : ℝ) (he : 0<ε) : ∀ᶠ q in atTop,
      β q * mean q ≤ 2+Real.log (multiplier G (1/4))+ε := by
    filter_upwards [large.eventually_ge_atTop 1,sides.eventually_ge_atTop 2,
      error.eventually (gt_mem_nhds he)] with q hb hn hδ
    exact (bound (n q) hn (β q) hb (P q)).trans (add_le_add le_rfl hδ.le)
  refine ⟨scaled,?_⟩
  have nonneg (q : ℕ) : 0 ≤ mean q := integral_nonneg (fun U => (G.price_range _).1)
  apply squeeze_zero' (Eventually.of_forall nonneg)
    _ (large.const_div_atTop (2+Real.log (multiplier G (1/4))+1))
  filter_upwards [scaled 1 zero_lt_one,large.eventually_gt_atTop 0] with q upper pos
  exact (le_div_iff₀' pos).mpr upper

end OctoberRecovery
#print axioms OctoberRecovery.tuned_wilson_geometry
#print axioms OctoberRecovery.tuned_wilson_plaquette
