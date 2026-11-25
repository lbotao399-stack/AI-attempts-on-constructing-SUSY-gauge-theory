-- SPDX-License-Identifier: Apache-2.0
import OctoberFourierDifference
import YM.Next.STATIONARY.Loops.Fourier

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Exterior YM.Bloch YM.Laurent Filter
open scoped Topology

private def modeSite (n : Side) (j : ℕ) : Site n :=
  wrap n (fun i => if i = 0 then (j : ℤ) else 0)

/-- The original finite Taylor coefficient on opposite transverse plane waves,
    divided by the number of sites, as in the submitted recording estimate. -/
def transverseMode {G : Gauge} {n : Side} (P : Link G n → ℝ) (i : G.ColorIndex) (j : ℕ) : ℂ :=
  let q := modeSite n j
  noteAt P 2 (glyph (m:=n) ![-q,q] ![i,i] ![coord 1,coord 1]) / (cents n : ℂ)

private theorem frequency {n : Side} {j : ℕ} (hj : 2*j ≤ n.val) :
    outphase (t:=1) ![-modeSite n j,modeSite n j] =
      axes (roads ((2*Real.pi/(n.val:ℝ)) • ((j:ℝ) • (step (0:Axis) : Track)))) := by
  have hn : 0 < n.val := n.property
  have liftq : lift (modeSite n j) = fun i : Axis => if i=0 then (j:ℤ) else 0 := by
    apply lift_eq_iff.mpr
    refine ⟨rfl,fun i => ?_⟩
    by_cases h : i=0 <;> simp only [h,if_true,if_false] <;> omega
  funext ⟨a,b⟩
  fin_cases a
  change ((n.val:ℂ)⁻¹*(2*(Real.pi:ℂ)*((lift (modeSite n j) b:ℤ):ℂ))) = _
  rw [liftq]
  by_cases hb : b=0
  · subst b
    simp [axes,roads,step,div_eq_mul_inv]
    ring
  · simp [axes,roads,step,hb]

theorem recorded_transverse_mode {G : Gauge} {n : Side} {P : Link G n → ℝ} {Y : Picture G 1} {e : ℝ}
    (rec : Recorded Y P (cents n*e)) (i : G.ColorIndex) (j : ℕ) (hj : 2*j ≤ n.val) :
    ‖transverseMode P i j - pressLens Y ![i,i] 1 1
      ((2*Real.pi/(n.val:ℝ)) • ((j:ℝ) • (step (0:Axis):Track)))‖ ≤ e := by
  let q := modeSite n j
  let A := noteAt P 2 (glyph (m:=n) ![-q,q] ![i,i] ![coord 1,coord 1])
  let f := pressLens Y ![i,i] 1 1 ((2*Real.pi/(n.val:ℝ)) • ((j:ℝ) • (step (0:Axis):Track)))
  let c := cents n
  have hc : 0 < c := cents_pos
  have nz : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h := rec ![-q,q] ![i,i] ![coord 1,coord 1]
  have sum0 : (∑ k : Fin 2, ![-q,q] k) = 0 := by simp [Fin.sum_univ_two]
  rw [collected, if_pos sum0,frequency hj] at h
  change ‖A - (c:ℂ)*f‖ ≤ c*e at h
  change ‖A/(c:ℂ)-f‖ ≤ e
  rw [show A/(c:ℂ)-f = (A-(c:ℂ)*f)/(c:ℂ) by field_simp]
  rw [norm_div, Complex.norm_real,Real.norm_of_nonneg hc.le,div_le_iff₀ hc,mul_comm e c]
  exact h

/-- The real second difference of three actual torus measurements converges
    to the coefficient in the October subtraction, at fixed block data. -/
theorem recorded_slope {G : Gauge} {m : ℕ → Side} {P : ∀ k, Link G (m k) → ℝ}
    {Y : Picture G 1} {v E : ℝ} {e : ℕ → ℝ} (hm : Tendsto (fun k => (m k).val) atTop atTop)
    (firm : ∀ i j, Firm v E (Y i j)) (record : ∀ k, Recorded Y (P k) (cents (m k)*e k))
    (rate : Tendsto (fun k => ((m k).val:ℝ)^2*e k) atTop (𝓝 0)) (i : G.ColorIndex) :
    Tendsto (fun k => ((transverseMode (P k) i 2-2*transverseMode (P k) i 1+transverseMode (P k) i 0) /
      ((2*Real.pi/(m k).val:ℝ):ℂ)^2).re) atTop (𝓝 (alphaPay i Y)) := by
  let x := (step (0:Axis) : Track)
  let t (k : ℕ) := 2*Real.pi/((m k).val:ℝ)
  let f := pressLens Y ![i,i] 1 1
  let read (j k : ℕ) := transverseMode (P k) i j
  let model (j k : ℕ) := f (t k • ((j:ℝ) • x))
  have side (k : ℕ) : 0 < ((m k).val:ℝ) := side_pos _
  have ht (k : ℕ) : 0 < t k := div_pos (by positivity) (side k)
  have hzero : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hcut : Tendsto t atTop cutRay := tendsto_nhdsWithin_iff.mpr
    ⟨hzero,Eventually.of_forall fun k => (ht k).ne'⟩
  have base := (ray_second_difference (priceL firm ![i,i] 1 1) x).comp hcut
  have main : Tendsto (fun k => (model 2 k-2*model 1 k+model 0 k)/(t k:ℂ)^2)
      atTop (𝓝 (2*speedy f 2 x)) := by
    simpa only [Function.comp_def, model,Nat.cast_ofNat,Nat.cast_one,one_smul,Nat.cast_zero,
      zero_smul,smul_zero,f] using base
  have error (j : ℕ) : Tendsto (fun k => (read j k-model j k)/(t k:ℂ)^2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g:=fun k => (((m k).val:ℝ)^2*e k)/(2*Real.pi)^2)
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hm.eventually_ge_atTop (2*j)] with k hk
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (ht k).le]
      calc
        _ ≤ e k/(t k)^2 := div_le_div_of_nonneg_right (recorded_transverse_mode (record k) i j hk) (sq_nonneg _)
        _ = _ := by dsimp [t]; field_simp [Real.pi_ne_zero,(side k).ne']
    · simpa using rate.div_const ((2*Real.pi)^2)
  have combined := main.add (((error 2).sub ((error 1).const_mul 2)).add (error 0))
  simp only [mul_zero,sub_zero,add_zero] at combined
  have result : Tendsto (fun k => (read 2 k-2*read 1 k+read 0 k)/(t k:ℂ)^2)
      atTop (𝓝 (2*speedy f 2 x)) := by
    apply combined.congr'
    filter_upwards with k
    ring
  simpa [alphaPay, leapTip, f,x,read,t, Function.comp_def,Complex.mul_re] using
    Complex.continuous_re.continuousAt.tendsto.comp result

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.recorded_transverse_mode
#print axioms OctoberRecovery.Stationary.recorded_slope
