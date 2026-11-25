-- SPDX-License-Identifier: Apache-2.0
import OctoberBareRegulatorTadpoleTrace
import OctoberGhostAnnulusSymbols
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology

private def tadCoeff (μ x q : ℝ) :=
  let y := (q+μ^2)⁻¹
  μ^20*(9*x^10*y+8*x^9*y^2+7*x^8*y^3+6*x^7*y^4+
    5*x^6*y^5+4*x^5*y^6+3*x^4*y^7+2*x^3*y^8+x^2*y^9)

/-- First two derivatives of the scalar two-insertion coefficient at the coincident
    Wilson symbol, retaining the repeated-node ninth inverse-power factors. -/
private theorem tad_jets (μ s : ℝ) (pos : 0<s+μ^2) :
    let x := (s+μ^2)⁻¹
    deriv (tadCoeff μ x) s = -165*μ^20*x^12 ∧
    iteratedDeriv 2 (tadCoeff μ x) s = 990*μ^20*x^13 := by
  intro x
  let F (y : ℝ) := μ^20*(9*x^10*y+8*x^9*y^2+7*x^8*y^3+6*x^7*y^4+
    5*x^6*y^5+4*x^5*y^6+3*x^4*y^7+2*x^3*y^8+x^2*y^9)
  let P (y : ℝ) := μ^20*(9*x^10+16*x^9*y+21*x^8*y^2+24*x^7*y^3+
    25*x^6*y^4+24*x^5*y^5+21*x^4*y^6+16*x^3*y^7+9*x^2*y^8)
  have p (y : ℝ) : HasDerivAt F (P y) y := by
    have h : DifferentiableAt ℝ F y := by dsimp [F]; fun_prop
    apply h.hasDerivAt.congr_deriv
    dsimp only [F,P]
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_add,deriv_fun_pow]
    left
    ring
  have p0 : P x=165*μ^20*x^10 := by dsimp [P]; ring
  have p1 : HasDerivAt P (660*μ^20*x^9) x := by
    have h : DifferentiableAt ℝ P x := by dsimp [P]; fun_prop
    apply h.hasDerivAt.congr_deriv
    dsimp only [P]
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_add,deriv_fun_pow]
    ring
  let g (q : ℝ) := (q+μ^2)⁻¹
  have dg (q : ℝ) (h : q+μ^2≠0) : HasDerivAt g (-(g q)^2) q := by
    apply (((hasDerivAt_id q).add_const (μ^2)).inv h).congr_deriv
    simp [g,inv_pow,div_eq_mul_inv]
  have d (q : ℝ) (h : q+μ^2≠0) : HasDerivAt (tadCoeff μ x) (P (g q)*(-(g q)^2)) q :=
    (p (g q)).comp q (dg q h)
  have loc : deriv (tadCoeff μ x) =ᶠ[𝓝 s] fun q => P (g q)*(-(g q)^2) := by
    filter_upwards [((continuous_id.add continuous_const).continuousAt (x:=s)).eventually_ne pos.ne'] with q h
    exact (d q h).deriv
  have second := (p1.comp s (dg s pos.ne')).mul (((dg s pos.ne').pow 2).neg)
  constructor
  · rw [(d s pos.ne').deriv]
    change P x*(-x^2)=_
    rw [p0]
    ring
  rw [iteratedDeriv_succ,iteratedDeriv_one,loc.deriv_eq]
  change deriv ((P ∘ g)*(-(g^2))) s = _
  rw [second.deriv]
  change (660*μ^20*x^9)*(-x^2)*(-x^2) + P x * (-((2:ℕ)*x^(2-1)*(-x^2)))=_
  rw [p0]
  ring

private theorem tad_shift (s a μ : ℝ) (h : 0<s+μ^2) :
    let x := (s+μ^2)⁻¹
    let q (t : ℝ) := s+2*(Real.cos a-Real.cos (a+t))
    iteratedDeriv 2 ((tadCoeff μ x) ∘ q) 0 =
      μ^20*(3960*x^13*(Real.sin a)^2-330*x^12*Real.cos a) := by
  intro x q
  have zero : q 0=s := by simp [q]
  have first (t : ℝ) : deriv q t=2*Real.sin (a+t) := by
    dsimp [q]
    simp (disch := fun_prop) [deriv_cos]
  have next : iteratedDeriv 2 q 0=2*Real.cos a := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext first]
    simp (disch := fun_prop) [deriv_sin]
  have outer : ContDiffAt ℝ 2 (tadCoeff μ x) s := by
    unfold tadCoeff
    fun_prop (disch := exact h.ne')
  have inner : ContDiffAt ℝ 2 q 0 := by dsimp [q]; fun_prop
  obtain ⟨d1,d2⟩ := tad_jets μ s h
  rw [iteratedDeriv_comp_two (zero.symm ▸ outer) inner,zero,d1,d2,first,next,add_zero]
  change _ = μ^20*(3960*((s+μ^2)⁻¹)^13*Real.sin a^2-330*((s+μ^2)⁻¹)^12*Real.cos a)
  ring

private theorem even_flare (D : ℂ) (c : ℝ) (f : ℝ → ℝ) (smooth : ContDiffAt ℝ 2 f 0) :
    flareY 2 (fun t => D+((c*(f t+f (-t)):ℝ):ℂ)) = ((c*(2*iteratedDeriv 2 f 0):ℝ):ℂ) := by
  have back : ContDiffAt ℝ 2 (fun t => f (-t)) 0 :=
    (show ContDiffAt ℝ 2 f (-(0:ℝ)) by simpa only [neg_zero] using smooth).comp 0 contDiffAt_id.neg
  have realpart (F : ℝ→ℝ) (h : ContDiffAt ℝ 2 F 0) :
      iteratedDeriv 2 (Complex.ofRealCLM ∘ F) 0 = ((iteratedDeriv 2 F (0:ℝ):ℝ):ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,Complex.ofRealCLM.iteratedFDeriv_comp_left h le_rfl,
      iteratedDeriv_eq_iteratedFDeriv]
    rfl
  change iteratedDeriv 2 (fun t : ℝ => D+((c*(f t+f (-t)):ℝ):ℂ)) 0=_
  rw [iteratedDeriv_const_add (by decide : 0<2)]
  change iteratedDeriv 2 (Complex.ofRealCLM ∘ (fun t => c*(f t+f (-t)))) 0=_
  rw [realpart _ (contDiffAt_const.mul (smooth.add back)),iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add smooth back,iteratedDeriv_comp_neg,neg_zero]
  congr 1
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
/-- The full bare ghost tadpole, including the vacuum inverse and the direct
    unregulated insertion, has the exact external second derivative below. -/
theorem bare_tadpole_second {ι : Type} (G : Gauge) (simple : G.Simple)
    (S : Burst ι (Fslot G)) (b : G.ColorIndex) (i : ι) (μ : ℝ) (mass : 0<μ)
    (small : μ≤1) (boost : S.boost i=step 0) (mark : S.mark i=(coord 1,b)) :
    let k := axes (S.lens i)
    let s := (shadeK k)^2
    let x := (s+μ^2)⁻¹
    flareY 2 (fun t => (upperJet S (fun _ => coring G μ) i t).trace) =
      ((8*G.casimir*(Real.sin (S.lens i 1))^2*μ^20/(s+μ^20*x^9)*
        (3960*x^13*(Real.sin (S.lens i 0))^2-330*x^12*Real.cos (S.lens i 0)):ℝ):ℂ) := by
  intro k s x
  let a : Fslot G := (coord 1,b)
  let p (t : ℝ) := axes (t • step (0:Axis) : Track)
  let q (t : ℝ) := s+2*(Real.cos (S.lens i 0)-Real.cos (S.lens i 0+t))
  let f := (tadCoeff μ x) ∘ q
  let T := s+μ^20*x^9
  let U := trace ((quarry G).arch a a 0 0 k)
  let direct := (throne μ k)⁻¹*(1-9*(μ:ℂ)^20*(soda μ k)⁻¹^10)*U
  have kreal : star k=k := axes_real _
  have s0 : stone k=(s:ℂ) := stone_real kreal
  have st (t : ℝ) : stone (k+p t)=(q t:ℂ) := by
    change stone (axes (S.lens i)+axes (t • step (0:Axis) : Track)) = _
    rw [← axes_solid,stone_shift,s0,← Complex.ofReal_add]
  have stneg (t : ℝ) : stone (k+-p t)=(q (-t):ℂ) := by
    rw [← st,show p (-t) = -(p t) by dsimp only [p]; rw [neg_smul,axes_flip]]
  have T0 : throne μ k=(T:ℂ) := by
    unfold throne satin damp soda
    rw [s0]
    dsimp only [T,x]
    push_cast
    ring
  have inv : ((coring G μ).tab k)⁻¹=(throne μ k)⁻¹ • 1 := by
    have pos : 0 < ‖throne μ k‖ :=
      (mul_pos (by norm_num) (peb_pos k mass)).trans_le (throne_pays kreal mass)
    rw [flakeTabs mass small k (YM.Work.F07.realStrip _ (by positivity) kreal),throneF,
      inverse_stamp _ (norm_pos_iff.mp pos)]
  have value (t : ℝ) : (upperJet S (fun _ => coring G μ) i t).trace =
      direct + ((4*G.casimir*(Real.sin (S.lens i 1))^2/T*(f t+f (-t)):ℝ):ℂ) := by
    simp only [upperJet,carre,storm,oozeY,springM,boost,mark]
    change trace (((coring G μ).tab k)⁻¹*((quarry G).arch a a (-(p t)) (p t) k+
      (chisel G μ).arch a a (-(p t)) (p t) k))=_
    rw [inv,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_add,
      quarry_arch_opposite,chisel_tadpole_trace G simple b (p t) k μ mass (axes_real _) kreal
        (by simp [p,axes,step])]
    dsimp only [direct,Function.comp_apply,f,tadCoeff,U]
    change (throne μ k)⁻¹ • (_ + (_+4*(G.casimir:ℂ)*(Complex.sin (↑(S.lens i 1)))^2* _)) = _
    dsimp only [soda]
    rw [s0,st,stneg,T0,← Complex.ofReal_sin]
    dsimp only [x,a]
    push_cast
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  have eqn : (fun t => (upperJet S (fun _ => coring G μ) i t).trace) =
      (fun t => direct + ((4*G.casimir*(Real.sin (S.lens i 1))^2/T*(f t+f (-t)):ℝ):ℂ)) :=
    funext value
  have pos : 0 < s+μ^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos mass)
  have q0 : q 0=s := by simp [q]
  have smooth : ContDiffAt ℝ 2 f 0 := by
    have A : ContDiffAt ℝ 2 (tadCoeff μ x) s := by
      unfold tadCoeff
      fun_prop (disch := exact pos.ne')
    have B : ContDiffAt ℝ 2 q 0 := by dsimp [q]; fun_prop
    have input : ContDiffAt ℝ 2 (tadCoeff μ x) (q 0) := by rw [q0]; exact A
    exact input.comp 0 B
  have deriv := tad_shift s (S.lens i 0) μ pos
  change iteratedDeriv 2 f 0=_ at deriv
  calc
    _ = flareY 2 (fun t => direct + ((4*G.casimir*(Real.sin (S.lens i 1))^2/T*(f t+f (-t)):ℝ):ℂ)) :=
      congrArg (flareY 2) eqn
    _ = _ := by
      rw [even_flare direct _ f smooth,deriv]
      congr 1
      dsimp only [T,x]
      ring

/-- Explicit twentieth-power annulus price for the original scalar tadpole. -/
theorem bare_tadpole_annulus {ι : Type} (G : Gauge) (simple : G.Simple)
    (S : Burst ι (Fslot G)) (b : G.ColorIndex) (i : ι) (μ : ℝ) (mass : 0<μ)
    (small : μ≤1) (box : FrontBox (S.lens i)) (annulus : μ≤flay (S.lens i))
    (boost : S.boost i=step 0) (mark : S.mark i=(coord 1,b)) :
    ‖flareY 2 (fun t => (upperJet S (fun _ => coring G μ) i t).trace)‖ ≤
      |G.casimir| *(31680*16^14+2640*16^13)*μ^20/(flay (S.lens i))^24 := by
  rw [bare_tadpole_second G simple S b i μ mass small boost mark,Complex.norm_real,Real.norm_eq_abs]
  let r := flay (S.lens i)
  let s := (shadeK (axes (S.lens i)))^2
  let x := (s+μ^2)⁻¹
  let T := s+μ^20*x^9
  let u := Real.sin (S.lens i 1)
  let v := Real.sin (S.lens i 0)
  let w := Real.cos (S.lens i 0)
  have hr : 0<r := mass.trans_le annulus
  have rad : r^2/16≤s := (shadeK_rectangle _ box).1
  have hs : 0<s := (by positivity : 0<r^2/16).trans_le rad
  have hden : 0<s+μ^2 := by positivity
  have hx : 0<x := inv_pos.mpr hden
  have ht : 0<T := by dsimp only [T]; positivity
  have hX : x≤16/r^2 := by
    change (s+μ^2)⁻¹≤16/r^2
    rw [inv_le_comm₀ hden (by positivity),inv_div]
    linarith [sq_nonneg μ]
  have hT : T⁻¹≤16/r^2 := by
    rw [inv_le_comm₀ ht (by positivity),inv_div]
    dsimp only [T]
    linarith [show 0≤μ^20*x^9 by positivity]
  have sine (j : Axis) : |Real.sin (S.lens i j)|≤r :=
    Real.abs_sin_le_abs.trans ((norm_le_pi_norm (S.lens i) j).trans (orbit_at _))
  have u2 : u^2≤r^2 := by simpa [u] using pow_le_pow_left₀ (abs_nonneg _) (sine 1) 2
  have v2 : v^2≤r^2 := by simpa [v] using pow_le_pow_left₀ (abs_nonneg _) (sine 0) 2
  have norm : |3960*x^13*v^2-330*x^12*w| ≤ 3960*x^13*r^2+330*x^12 := by
    calc
      _ ≤ |3960*x^13*v^2| + |330*x^12*w| := abs_sub _ _
      _ = 3960*x^13*v^2 + 330*x^12*|w| := by
        rw [abs_of_nonneg (by positivity : 0≤3960*x^13*v^2),abs_mul,
          abs_of_nonneg (by positivity : 0≤330*x^12)]
      _ ≤ 3960*x^13*r^2 + 330*x^12*1 := by gcongr; exact Real.abs_cos_le_one _
      _ = _ := by ring
  change |8*G.casimir*u^2*μ^20/T*(3960*x^13*v^2-330*x^12*w)|≤_
  rw [div_eq_mul_inv,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),
    abs_of_nonneg (sq_nonneg u),abs_of_nonneg (by positivity : 0≤μ^20),abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ 8*|G.casimir| *r^2*μ^20*(16/r^2)*
        (3960*(16/r^2)^13*r^2+330*(16/r^2)^12) := by
      apply mul_le_mul
      · gcongr
      · exact norm.trans (by gcongr)
      · exact abs_nonneg _
      · positivity
    _ = _ := by change _=|G.casimir| *(31680*16^14+2640*16^13)*μ^20/r^24; field_simp; ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_tadpole_second

#print axioms OctoberRecovery.Stationary.bare_tadpole_annulus
