-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumShell

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Exterior YM.Stationary.Audience MeasureTheory Filter
open scoped Topology

private theorem quadratic_quotient (k : Track) (hk : 0 < flay k) (u v : ℂ) :
    flareY 2 ((fun t : ℝ => u+v*(t:ℂ)^2) / laxa k) =
      2*v/pebb k - 2*u/(pebb k)^2 + 8*u*(k 0:ℂ)^2/(pebb k)^3 := by
  let H := fun t : ℝ => u+v*(t:ℂ)^2
  have hH : AnalyticAt ℝ H 0 := analyticAt_const.add (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt 0).pow 2))
  have hz : laxa k 0 = pebb k := by simp [laxa]
  have hD : laxa k = fun t : ℝ => pebb k+(2*(k 0:ℂ))*(t:ℂ)+(1:ℂ)*(t:ℂ)^2 := by
    funext t; rw [axa]; ring
  have top : H = fun t : ℝ => u+0*(t:ℂ)+v*(t:ℂ)^2 := by ext t; simp [H]
  change flareY 2 (H / laxa k) = _
  rw [divCatch _ _ (laxa_green k) hH (hz ▸ laxa_nz hk),
    show flareY 2 H = _ from top ▸ (binomialV ..).1,
    show flareY 1 H = _ from top ▸ (binomialV ..).2,
    show flareY 1 (laxa k) = _ from hD ▸ (binomialV ..).2,
    show flareY 2 (laxa k) = _ from hD ▸ (binomialV ..).1,hz]
  simp only [H,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  ring

/-- The two unweighted traces in the original determinant convention. The
    vector trace contains four orbital copies and its spin contribution. -/
theorem determinant_channels {ι : Type} {G : Gauge} {S : Burst ι (Fslot G)}
    (b : G.ColorIndex) (h : G.Simple) (i : ι) (hp : 0 < flay (S.lens i))
    (hS : S.boost i = step 0) (hv : S.mark i = (coord 1,b)) :
    let k := S.lens i
    let u := 8*(G.casimir:ℂ)*(-(k 1:ℂ)^2/(flay k:ℂ)^6 +
      4*(k 1:ℂ)^2*(k 0:ℂ)^2/(flay k:ℂ)^8)
    flareY 2 (fun t => (haloC S (hurr (G:=G)) i t).trace) = u ∧
    flareY 2 (fun t => (haloC S (herr (G:=G)) i t).trace) =
      4*u + 16*(G.casimir:ℂ)/(flay k:ℂ)^4 := by
  intro k u
  let x := pebb k
  let c := (G.casimir:ℂ)
  let a := 4*c*(k 1:ℂ)^2/x
  have vertex : perL k ^ 2 = -4*(k 1:ℂ)^2 := by
    unfold perL tachy
    linear_combination 4*(k 1:ℂ)^2 * Complex.I_mul_I
  have scalar := (waveOrb b k hp i h hS hv rfl).trans (Eventually.of_forall fun t =>
    (show _ = (((fun t : ℝ => a+0*(t:ℂ)^2)/laxa k) : ℝ → ℂ) t by
      rw [Pi.div_apply,vertex]
      dsimp [a,c,x]
      ring))
  have vector := (waveVec b k hp i h hS hv rfl).trans (Eventually.of_forall fun t =>
    (show _ = (((fun t : ℝ => 4*a+(8*c/x)*(t:ℂ)^2)/laxa k) : ℝ → ℂ) t by
      rw [Pi.div_apply,vertex]
      dsimp [a,c,x]
      ring))
  have regular : (flay k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  constructor
  · rw [flare_tape scalar,quadratic_quotient k hp]
    dsimp [a,x,u,c]
    rw [pebbFl]
    field_simp [regular]
    ring
  · rw [flare_tape vector,quadratic_quotient k hp]
    dsimp [a,x,u,c]
    rw [pebbFl]
    field_simp [regular]
    ring

/-- The submitted continuum bubble coefficient, recovered from its two traces. -/
theorem haloRate {ι : Type} {G : Gauge} {S : Burst ι (Fslot G)}
    (b : G.ColorIndex) (h : G.Simple) (i : ι) (hp : 0 < flay (S.lens i))
    (hS : S.boost i = step 0) (hv : S.mark i = (coord 1,b)) :
    flareY 2 (fun t => (haloC S (hurr (G:=G)) i t).trace) -
      (1/2:ℂ)*flareY 2 (fun t => (haloC S (herr (G:=G)) i t).trace) =
      2*(poleVec G (S.lens i):ℂ) := by
  obtain ⟨ghost,vector⟩ := determinant_channels b h i hp hS hv
  rw [ghost,vector]
  unfold poleVec
  push_cast
  ring

/-- The separately weighted logarithms of the ghost and vector bubbles. -/
theorem logarithmic_channels {G : Gauge} {μ : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1) :
    let u (x : Gaia) := 8*G.casimir*(-opJen (springAx 1) x 2+4*jetMix x 1 0)
    let v (x : Gaia) := 4*u x+16*G.casimir*snowY x
    cartWeight*(∫ x in orbShell μ,(1/2:ℝ)*u x) =
        -G.casimir/(24*Real.pi^2)*Real.log μ⁻¹ ∧
    cartWeight*(∫ x in orbShell μ,-(1/4:ℝ)*v x) =
        -10*G.casimir/(24*Real.pi^2)*Real.log μ⁻¹ := by
  intro u v
  have radial : IntegrableOn snowY (orbShell μ) volume := by
    change IntegrableOn (fun x : Gaia => (‖x‖^4)⁻¹) _ _
    simpa using geoS hμ (fun _ => 1) continuous_const 4
  have angular := joy_paid hμ (springAx 1) 2
  have mixed := (joy_meal hμ 1 0).const_mul 4
  have hu : IntegrableOn u (orbShell μ) volume :=
    (angular.neg.add mixed).const_mul _
  have iu : (∫ x in orbShell μ, u x) = 8*G.casimir*(-landX μ/4+4*(landX μ/24)) := by
    unfold u
    rw [integral_const_mul,integral_add (f:=fun x => -opJen (springAx 1) x 2) angular.neg mixed,
      integral_neg,integral_const_mul]
    change 8*G.casimir*(-joyAx μ (springAx 1) 2+4*joyMix μ 1 0) = _
    rw [joy_two hμ, joy_heights hμ 1 0 (by decide)]
    ring
  have iv : (∫ x in orbShell μ, v x) = 4*(∫ x in orbShell μ,u x)+16*G.casimir*landX μ := by
    unfold v
    rw [integral_add (hu.const_mul 4) (radial.const_mul _),integral_const_mul 4,integral_const_mul (16*G.casimir)]
    rfl
  have ir : landX μ = _ := polar_m μ hμ h1
  constructor
  · rw [integral_const_mul,iu,ir]
    unfold cartWeight
    field_simp
    ring
  · rw [integral_const_mul,iv,iu,ir]
    unfold cartWeight
    field_simp
    ring

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.determinant_channels
#print axioms OctoberRecovery.Stationary.haloRate
#print axioms OctoberRecovery.Stationary.logarithmic_channels
