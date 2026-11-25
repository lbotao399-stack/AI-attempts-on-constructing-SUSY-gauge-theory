-- SPDX-License-Identifier: Apache-2.0
import OctoberGhostAnnulusDerivative

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology

private theorem real_flare (F : ℝ → ℝ) (h : ContDiffAt ℝ 2 F 0) :
    flareY 2 (fun t => (F t:ℂ)) = ((iteratedDeriv 2 F (0:ℝ) : ℝ) : ℂ) := by
  change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ F) 0 1 = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left h le_rfl,iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- Difference between the full regulated ghost bubble and its massless Wilson-lattice
    bubble, after the source's raw external second derivative. -/
theorem bare_ghost_annulus (G : Gauge) (simple : G.Simple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} (S : Burst ι (Fslot G)) (b : G.ColorIndex) (i : ι)
    (μ : ℝ), 0 < μ → μ ≤ 1 → FrontBox (S.lens i) → μ ≤ flay (S.lens i) →
    S.boost i=step 0 → S.mark i=(coord 1,b) →
    let k := axes (S.lens i)
    ‖flareY 2 (fun t : ℝ =>
      let p := axes (t • step (0:Axis) : Track)
      (lowerJet S (fun _ => coring G μ) i t).trace -
      4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2/(stone k*stone (k+p)))‖
      ≤ C*μ^20/(flay (S.lens i))^24 := by
  obtain ⟨B,hB,H⟩ := ghost_real_annulus
  refine ⟨|4*G.casimir| * B,mul_nonneg (abs_nonneg _) hB,?_⟩
  intro ι S b i μ mass small box ann boost mark k
  let s := (shadeK k)^2
  let q (t : ℝ) := s+2*(Real.cos (S.lens i 0)-Real.cos (S.lens i 0+t))
  let x := (s+μ^2)⁻¹
  let y (t : ℝ) := (q t+μ^2)⁻¹
  let F (t : ℝ) := (Real.sin (S.lens i 1))^2 *
    ((1-μ^20*x*y t*(x^2+x*y t+(y t)^2)*(x^6+x^3*(y t)^3+(y t)^6))^2 /
     ((s+μ^20*x^9)*(q t+μ^20*(y t)^9))-1/(s*q t))
  let p (t : ℝ) := axes (t • step (0:Axis) : Track)
  have s0 : stone k=(s:ℂ) := stone_real (axes_real _)
  have st (t : ℝ) : stone (k+p t) = (q t:ℂ) := by
    change stone (axes (S.lens i)+axes (t • step (0:Axis) : Track)) = _
    rw [← axes_solid,stone_shift,s0,← Complex.ofReal_add]
  have value (t : ℝ) :
      (lowerJet S (fun _ => coring G μ) i t).trace -
        4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2/(stone k*stone (k+p t)) =
      ((4*G.casimir*F t:ℝ):ℂ) := by
    rw [bare_ghost_bubble S b i t μ mass small simple boost mark]
    change 4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2*
      (1-(μ:ℂ)^20*(soda μ k)⁻¹*(soda μ (k+p t))⁻¹*
        (((soda μ k)⁻¹)^2+(soda μ k)⁻¹*(soda μ (k+p t))⁻¹+((soda μ (k+p t))⁻¹)^2)*
        (((soda μ k)⁻¹)^6+((soda μ k)⁻¹)^3*((soda μ (k+p t))⁻¹)^3+((soda μ (k+p t))⁻¹)^6))^2 /
      (throne μ k*throne μ (k+p t)) - _ = _
    unfold throne satin damp soda
    rw [s0,st]
    dsimp only [F,x,y]
    push_cast
    have ninth (w : ℂ) : (μ:ℂ)^2*((μ:ℂ)^2*w⁻¹)^9=(μ:ℂ)^20*(w⁻¹)^9 := by ring
    rw [ninth,ninth]
    ring
  have hr : 0 < flay (S.lens i) := mass.trans_le ann
  have hs : 0 < s := (by positivity : 0 < (flay (S.lens i))^2/16).trans_le
    (shadeK_rectangle _ box).1
  have q0 : q 0=s := by simp [q]
  have a : 0 < s+μ^2 := by positivity
  have d : 0 < s+μ^20*(s+μ^2)⁻¹^9 := by positivity
  have smooth : ContDiffAt ℝ 2 F 0 := by
    dsimp only [F,x,y]
    fun_prop (disch := (simp only [q0]; positivity))
  change ‖flareY 2 (fun t : ℝ =>
    (lowerJet S (fun _ => coring G μ) i t).trace -
      4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2/(stone k*stone (k+p t)))‖ ≤ _
  simp_rw [value]
  rw [real_flare _ (contDiffAt_const.mul smooth),iteratedDeriv_const_mul_field,
    Complex.norm_real,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |4*G.casimir| * (B*μ^20/(flay (S.lens i))^24) :=
      mul_le_mul_of_nonneg_left (H (S.lens i) box μ mass ann) (abs_nonneg _)
    _ = _ := by ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_ghost_annulus
