-- SPDX-License-Identifier: Apache-2.0
import OctoberGhostAnnulusSymbols
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology

-- The arguments are the mass squared and the translated Wilson symbol, both divided
-- by the incoming positive Wilson symbol. The tenth power of the first argument
-- will be factored out of the entire difference.
private def regulatorSpot (m z : ℝ) :=
  let x := (1+m)⁻¹
  let y := (z+m)⁻¹
  x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)

private def regulatorGap (m z : ℝ) :=
  let a := (1+m)⁻¹^9
  let b := (z+m)⁻¹^9
  let v := m^10
  let h := regulatorSpot m z
  (z*(-2*h+v*h^2)-b-z*a-v*a*b)/(z*(1+v*a)*(z+v*b))

private theorem gap_factor (m z : ℝ) (hm : 0 ≤ m) (hz : 0 < z) :
    let a := (1+m)⁻¹^9
    let b := (z+m)⁻¹^9
    (1-m^10*regulatorSpot m z)^2/((1+m^10*a)*(z+m^10*b)) - 1/z =
    m^10*regulatorGap m z := by
  intro a b
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have h1 : 0 < 1+m^10*a := by positivity
  have h2 : 0 < z+m^10*b := by positivity
  change _ = m^10 * ((z*(-2*regulatorSpot m z+m^10*(regulatorSpot m z)^2)-b-z*a-m^10*a*b) /
    (z*(1+m^10*a)*(z+m^10*b)))
  field_simp [hz.ne',h1.ne',h2.ne']
  ring

private theorem gap_smooth (m z : ℝ) (hm : 0 ≤ m) (hz : 0 < z) (n : ℕ) :
    ContDiffAt ℝ n (Function.uncurry regulatorGap) (m,z) := by
  have a : 0 < 1+m := by positivity
  have b : 0 < z+m := by positivity
  have p : 0 < 1+m^10*(1+m)⁻¹^9 := by positivity
  have q : 0 < z+m^10*(z+m)⁻¹^9 := by positivity
  unfold Function.uncurry regulatorGap regulatorSpot
  dsimp only
  fun_prop (disch := first | positivity | exact a.ne' | exact b.ne' | exact hz.ne')

private theorem right_smooth {F : ℝ → ℝ → ℝ} {m z : ℝ} {n : ℕ}
    (h : ContDiffAt ℝ (n+1:ℕ) (Function.uncurry F) (m,z)) :
    ContDiffAt ℝ n (Function.uncurry (fun a y => deriv (F a) y)) (m,z) := by
  let U (a : ℝ×ℝ) (y : ℝ) := F a.1 y
  have hU : ContDiffAt ℝ (n+1:ℕ) (Function.uncurry U) ((m,z),z) :=
    h.comp (f:=fun w : (ℝ×ℝ)×ℝ => (w.1.1,w.2)) ((m,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ n (fun w : ℝ×ℝ => fderiv ℝ (U w) w.2) (m,z) :=
    hU.fderiv contDiffAt_snd (by simp)
  exact hd.clm_apply (contDiffAt_const (c:=1))

private theorem gap_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ Icc (0:ℝ) 16,
    |deriv (regulatorGap m) 1| ≤ C ∧ |iteratedDeriv 2 (regulatorGap m) 1| ≤ C := by
  have h1 : ContinuousOn (fun m => deriv (regulatorGap m) 1) (Icc (0:ℝ) 16) := by
    intro m hm
    have h := right_smooth (n:=0) (gap_smooth m 1 hm.1 zero_lt_one 1)
    exact (h.continuousAt.comp (f:=fun w : ℝ => (w,(1:ℝ))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have h2 : ContinuousOn (fun m => iteratedDeriv 2 (regulatorGap m) 1) (Icc (0:ℝ) 16) := by
    intro m hm
    have h := right_smooth (n:=0) (right_smooth (n:=1) (gap_smooth m 1 hm.1 zero_lt_one 2))
    simp only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ]
    exact (h.continuousAt.comp (f:=fun w : ℝ => (w,(1:ℝ))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨max 0 (max A B),le_max_left ..,fun m hm => ⟨?_,?_⟩⟩
  · exact (hA m hm).trans ((le_max_left A B).trans (le_max_right ..))
  · exact (hB m hm).trans ((le_max_right A B).trans (le_max_right ..))

private theorem slice_smooth (m : ℝ) (hm : 0 ≤ m) :
    ContDiffAt ℝ 2 (regulatorGap m) 1 :=
  (gap_smooth m 1 hm zero_lt_one 2).comp 1 (contDiffAt_const.prodMk contDiffAt_id)

private theorem shift_jets (q s : ℝ) :
    let f (t : ℝ) := 1+2*(Real.cos q-Real.cos (q+t))/s
    f 0 = 1 ∧ deriv f 0 = 2*Real.sin q/s ∧ iteratedDeriv 2 f 0 = 2*Real.cos q/s := by
  intro f
  have h1 (t : ℝ) : deriv f t = 2*Real.sin (q+t)/s := by
    dsimp only [f]
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub,deriv_cos,deriv_fun_mul,
      div_eq_mul_inv]
  refine ⟨by simp [f],by simpa using h1 0,?_⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,funext h1]
  simp (disch := fun_prop) [deriv_fun_mul,deriv_sin,div_eq_mul_inv]

/-- The normalized difference has two ordinary external-momentum derivatives bounded
    independently of the regulator after extracting its twentieth power. -/
private theorem gap_external_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Track), FrontBox k → ∀ μ : ℝ, 0 < μ → μ ≤ flay k →
    let r := flay k
    let s := (shadeK (axes k))^2
    let m := μ^2/s
    let z := fun t : ℝ => 1+2*(Real.cos (k 0)-Real.cos (k 0+t))/s
    |iteratedDeriv 2 ((regulatorGap m) ∘ z) 0| ≤ C/r^2 := by
  obtain ⟨C,hC,H⟩ := gap_bounds
  refine ⟨1056*C,by positivity,?_⟩
  intro k box μ hμ ann r s m z
  have hr : 0 < r := hμ.trans_le ann
  have hlow : r^2/16 ≤ s := (shadeK_rectangle k box).1
  have hs : 0 < s := (by positivity : 0 < r^2/16).trans_le hlow
  have hm : m ∈ Icc (0:ℝ) 16 := by
    refine ⟨div_nonneg (sq_nonneg _) hs.le,?_⟩
    rw [div_le_iff₀ hs]
    nlinarith only [hlow,pow_le_pow_left₀ hμ.le ann 2]
  have sin0 : |Real.sin (k 0)| ≤ r :=
    Real.abs_sin_le_abs.trans ((norm_le_pi_norm k (0:Axis)).trans (orbit_at k))
  have hz : ContDiffAt ℝ 2 z 0 := by dsimp [z]; fun_prop
  obtain ⟨zero,d1,d2⟩ := shift_jets (k 0) s
  change z 0=1 at zero
  change deriv z 0=2*Real.sin (k 0)/s at d1
  change iteratedDeriv 2 z 0=2*Real.cos (k 0)/s at d2
  rw [iteratedDeriv_comp_two (zero.symm ▸ slice_smooth m hm.1) hz,zero,d1,d2]
  have step1 : |2*Real.sin (k 0)/s| ≤ 32/r := by
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_div_iff₀ hs hr]
    nlinarith only [mul_le_mul_of_nonneg_right sin0 hr.le,hlow]
  have step2 : |2*Real.cos (k 0)/s| ≤ 32/r^2 := by
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_div_iff₀ hs (sq_pos_of_pos hr)]
    nlinarith only [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (k 0)) (sq_nonneg r),hlow]
  calc
    _ ≤ |iteratedDeriv 2 (regulatorGap m) 1| * |2*Real.sin (k 0)/s|^2 +
      |deriv (regulatorGap m) 1| * |2*Real.cos (k 0)/s| := by
        apply (abs_add_le ..).trans_eq
        rw [abs_mul,abs_mul,abs_pow]
    _ ≤ C*(32/r)^2+C*(32/r^2) := by
      gcongr
      · exact (H m hm).2
      · exact (H m hm).1
    _ = _ := by field_simp; ring

private theorem incoming_rescale (μ s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
    let x := (s+μ^2)⁻¹
    let y := (s*z+μ^2)⁻¹
    let m := μ^2/s
    (1-μ^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6))^2 /
      ((s+μ^20*x^9)*(s*z+μ^20*y^9)) - 1/(s*(s*z)) =
      (m^10/s^2)*regulatorGap m z := by
  intro x y m
  let a := (1+m)⁻¹
  let b := (z+m)⁻¹
  have fact (w : ℝ) : s*w+μ^2=s*(w+m) := by dsimp [m]; field_simp
  have hx : x=a/s := by
    change (s+μ^2)⁻¹=_
    rw [show s+μ^2=s*(1+m) by simpa only [mul_one] using fact 1,_root_.mul_inv_rev]
    rfl
  have hy : y=b/s := by dsimp only [y]; rw [fact,_root_.mul_inv_rev]; rfl
  have hv : μ^20=m^10*s^10 := by dsimp [m]; field_simp
  have vd : μ^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6) = m^10*regulatorSpot m z := by
    change _ = m^10*(a*b*(a^2+a*b+b^2)*(a^6+a^3*b^3+b^6))
    rw [hx,hy,hv]
    field_simp
  have L : s+μ^20*x^9=s*(1+m^10*a^9) := by rw [hx,hv]; field_simp
  have R : s*z+μ^20*y^9=s*(z+m^10*b^9) := by rw [hy,hv]; field_simp
  rw [vd,L,R]
  have hm : 0 ≤ m := div_nonneg (sq_nonneg _) hs.le
  have eq := gap_factor m z hm hz
  change (1-m^10*regulatorSpot m z)^2/((1+m^10*a^9)*(z+m^10*b^9)) - 1/z =
    m^10*regulatorGap m z at eq
  calc
    _ = ((1-m^10*regulatorSpot m z)^2/((1+m^10*a^9)*(z+m^10*b^9)) - 1/z)/s^2 := by
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    _ = _ := by rw [eq]; ring

/-- Regulator contribution to the bare ghost second transverse momentum derivative,
    in the original real lattice dispersion before taking the adjoint trace. -/
theorem ghost_real_annulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Track, FrontBox k → ∀ μ : ℝ, 0 < μ → μ ≤ flay k →
    let s := (shadeK (axes k))^2
    let q := fun t : ℝ => s+2*(Real.cos (k 0)-Real.cos (k 0+t))
    let x := (s+μ^2)⁻¹
    let y := fun t => (q t+μ^2)⁻¹
    |iteratedDeriv 2 (fun t : ℝ => (Real.sin (k 1))^2 *
      ((1-μ^20*x*y t*(x^2+x*y t+(y t)^2)*(x^6+x^3*(y t)^3+(y t)^6))^2 /
        ((s+μ^20*x^9)*(q t+μ^20*(y t)^9))-1/(s*q t))) 0|
      ≤ C*μ^20/(flay k)^24 := by
  obtain ⟨C,hC,H⟩ := gap_external_estimate
  refine ⟨16^12*C,by positivity,?_⟩
  intro k box μ mass ann s q x y
  let r := flay k
  let m := μ^2/s
  let z := fun t : ℝ => 1+2*(Real.cos (k 0)-Real.cos (k 0+t))/s
  have hr : 0 < r := mass.trans_le ann
  have low : r^2/16 ≤ s := (shadeK_rectangle k box).1
  have hs : 0 < s := (by positivity : 0 < r^2/16).trans_le low
  have qz (t : ℝ) : q t=s*z t := by dsimp [q,z]; field_simp
  have zero : z 0=1 := (shift_jets (k 0) s).1
  have hz : ContinuousAt z 0 := by dsimp [z]; fun_prop
  have nz : ∀ᶠ t in 𝓝 0, 0 < z t := hz.eventually (Ioi_mem_nhds (zero.symm ▸ zero_lt_one))
  have hloc : (fun t : ℝ => (Real.sin (k 1))^2 *
      ((1-μ^20*x*y t*(x^2+x*y t+(y t)^2)*(x^6+x^3*(y t)^3+(y t)^6))^2 /
        ((s+μ^20*x^9)*(q t+μ^20*(y t)^9))-1/(s*q t))) =ᶠ[𝓝 0]
      fun t => ((Real.sin (k 1))^2*(m^10/s^2))*((regulatorGap m) ∘ z) t := by
    filter_upwards [nz] with t ht
    dsimp only [y]
    rw [qz t]
    rw [show _ = _ from incoming_rescale μ s (z t) hs ht]
    simp only [Function.comp_apply]
    ring
  rw [hloc.iteratedDeriv_eq 2,iteratedDeriv_const_mul_field,abs_mul,
    abs_of_nonneg (by dsimp [m]; positivity : 0 ≤ (Real.sin (k 1))^2*(m^10/s^2))]
  have price : |iteratedDeriv 2 ((regulatorGap m) ∘ z) 0| ≤ C/r^2 := H k box μ mass ann
  have sin1 : |Real.sin (k 1)| ≤ r :=
    Real.abs_sin_le_abs.trans ((norm_le_pi_norm k (1:Axis)).trans (orbit_at k))
  have bound : (Real.sin (k 1))^2 ≤ r^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) sin1 2
  have invs : s⁻¹ ≤ 16/r^2 := by rw [inv_le_comm₀ hs (by positivity),inv_div]; exact low
  calc
    _ ≤ r^2*((μ^2)^10*(16/r^2)^12)*(C/r^2) := by
      rw [show m^10/s^2 = (μ^2)^10*(s⁻¹)^12 by dsimp [m]; rw [div_pow]; field_simp]
      gcongr
    _ = _ := by change _ = 16^12*C*μ^20/r^24; field_simp

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.ghost_real_annulus
