import SectorGap.Projection
import Recon.Proof.StripFacts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Uniqueness for positive-energy matrix coefficients on a line

The square argument is adapted from Recon.Strip.near and Recon.Strip.zero.
Only an open interval of the lower boundary is known here.
-/

noncomputable section
open scoped Topology Real InnerProductSpace
open MeasureTheory Filter Complex Set GoT
open Recon.Strip (sq sq_im op_cl op_open op_convex)
open Recon.Fixed (cl op)

namespace SectorGap.Line

variable {g : ℂ → ℂ} {c r : ℝ}

theorem near (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (h0 : ∀ s : ℝ, |s-c| < r → g s = 0) {z : ℂ} (h : 0 < z.im) (h' : z.im ≤ π / 2) (sm : |z.re-c| + z.im < r) :
    g z = 0 := by
  have hy := neg_lt_self h
  have cs : closure (sq z.im) = Icc (-z.im) z.im ×ℂ Icc (-z.im) z.im := by rw [Recon.Strip.sq, closure_reProdIm, closure_Ioo hy.ne]
  have co (c : ℂ) (hr : ∀ w : ℂ, |w.re| ≤ z.im → |w.im| ≤ z.im → |(c * w).im| ≤ z.im)
      (hr' : ∀ w : ℂ, |w.re| < z.im → |w.im| < z.im → |(c * w).im| < z.im) : DiffContOnCl ℂ (fun w => g (z + c * w)) (sq z.im) := by
    refine ⟨hd.comp (by fun_prop) fun w hw => ?_, hc.comp (by fun_prop) fun w hw => ?_⟩
    · have := abs_lt.1 (hr' w (sq_im hw).1 (sq_im hw).2)
      exact ⟨by rw [add_im]; linarith, by rw [add_im]; linarith⟩
    · rw [cs] at hw
      have := abs_le.1 (hr w (abs_le.2 hw.1) (abs_le.2 hw.2))
      exact ⟨by rw [add_im]; linarith, by rw [add_im]; linarith⟩
  have edge (w : ℂ) (e : w.im = -z.im) (b : |w.re| ≤ z.im) : g (z + w) = 0 := by
    have : z + w = ((z + w).re : ℂ) := Complex.ext rfl (by simp [e])
    rw [this]
    apply h0
    rw [add_re, add_sub_right_comm]
    exact (abs_add_le _ _).trans_lt ((add_le_add le_rfl b).trans_lt sm)
  have bd : Bornology.IsBounded (sq z.im) := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have key := eqOn_of_eqOn_frontier (f := fun w => (g (z + 1 * w) * g (z + -1 * w)) * (g (z + I * w) * g (z + -I * w))) (g := fun _ => 0) bd
    (((co 1 (by simp) (by simp)).smul (co (-1) (by simp) (by simp))).smul
      ((co I (by simp +contextual) (by simp +contextual)).smul (co (-I) (by simp +contextual) (by simp +contextual)))) diffContOnCl_const
    (fun w hw => by
      dsimp only
      have hcl := frontier_subset_closure hw
      rw [cs] at hcl
      have xr := abs_le.mpr hcl.1
      have xi := abs_le.mpr hcl.2
      rw [Recon.Strip.sq, frontier_reProdIm, frontier_Ioo hy] at hw
      rcases hw with ⟨-, e | e⟩ | ⟨e | e, -⟩
      · rw [edge (1 * w) (by simpa using e) (by simpa using xr)]; simp
      · have e : w.im = z.im := e
        rw [edge (-1 * w) (by simp [e]) (by simpa using xr)]; simp
      · have e : w.re = -z.im := e
        rw [edge (I * w) (by simp [e]) (by simpa using xi)]; simp
      · have e : w.re = z.im := e
        rw [edge (-I * w) (by simp [e]) (by simpa using xi)]; simp)
    (show (0 : ℂ) ∈ sq z.im from ⟨⟨by simpa using h, by simpa using h⟩, ⟨by simpa using h, by simpa using h⟩⟩)
  simpa using key

theorem from_interval (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op)
    (hr : 0 < r) (h0 : ∀ s : ℝ, |s-c| < r → g s = 0) : ∀ t ∈ cl, g t = 0 := by
  have hp := Real.pi_pos
  let y := min (r / 2) (π / 4)
  let p := (c : ℂ) + y * I
  have ypos : 0 < y := lt_min (by linarith) (by linarith)
  have ylt : y < π / 2 := (min_le_right _ _).trans_lt (by linarith)
  have yr : y < r := (min_le_left _ _).trans_lt (by linarith)
  have mem : p ∈ op := by
    exact ⟨by simpa [p] using ypos, by simpa [p] using ylt.trans (half_lt_self hp)⟩
  have h1 : EqOn g 0 op := (hd.analyticOnNhd op_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    op_convex.isPreconnected mem (by
      have small : IsOpen {z : ℂ | |z.re-c| + z.im < r} := isOpen_lt (by fun_prop) continuous_const
      have : (op ∩ {z | z.im < π / 2}) ∩ {z | |z.re-c| + z.im < r} ∈ 𝓝 p :=
        ((op_open.inter (isOpen_lt continuous_im continuous_const)).inter small).mem_nhds
          ⟨⟨mem, by simpa [p] using ylt⟩, by simpa [p] using yr⟩
      filter_upwards [this] with z h using near hc hd h0 h.1.1.1 h.1.2.le h.2)
  have dn : cl ⊆ closure op := fun t ht => by
    have : op = im ⁻¹' Ioo 0 π := rfl
    rw [this, closure_preimage_im, closure_Ioo hp.ne]; exact ht
  exact h1.of_subset_closure hc continuousOn_const op_cl dn

def phase (L : E4 → ℝ) (z : ℂ) (p : E4) := cexp (z * (I * L p))

theorem magnitude (L : E4 → ℝ) (z : ℂ) (p : E4) :
    ‖phase L z p‖ = Real.exp (-(z.im * L p)) := by
  simp [phase, norm_exp]

theorem regular {μ : Measure E4} [IsFiniteMeasure μ] {L : E4 → ℝ}
    (cont : Continuous L) (nn : ∀ᵐ p ∂μ, 0 ≤ L p) :
    ContinuousOn (fun z => ∫ p, phase L z p ∂μ) cl ∧
    DifferentiableOn ℂ (fun z => ∫ p, phase L z p ∂μ) op := by
  have bnd (z : ℂ) (hz : z ∈ cl) : ∀ᵐ p ∂μ, ‖phase L z p‖ ≤ (1 : ℝ) := by
    filter_upwards [nn] with p hp
    rw [magnitude, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hz.1 hp)
  have m (z : ℂ) : AEStronglyMeasurable (phase L z) μ :=
    (show Continuous (phase L z) by unfold phase; fun_prop).aestronglyMeasurable
  refine ⟨continuousOn_of_dominated (fun z _ => m z) bnd (integrable_const _)
    (.of_forall fun p => by unfold phase; fun_prop), ?_⟩
  intro z hz
  have h : 0 < z.im / 2 := half_pos hz.1
  let D := fun (x : ℂ) (p : E4) => phase L x p * (I * L p)
  have dm : AEStronglyMeasurable (D z) μ :=
    (show Continuous (D z) by unfold D phase; fun_prop).aestronglyMeasurable
  have int : Integrable (phase L z) μ :=
    (integrable_const (1 : ℝ)).mono' (m z) (bnd z (op_cl hz))
  have major : ∀ᵐ p ∂μ, ∀ x ∈ Metric.ball z (z.im / 2), ‖D x p‖ ≤ (z.im / 2)⁻¹ := by
    filter_upwards [nn] with p hp
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hh := (abs_im_le_norm (x-z)).trans_lt hx
    rw [sub_im, abs_lt] at hh
    have a : z.im / 2 ≤ x.im := by linarith
    simp only [D, norm_mul, magnitude, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
      le_div_iff₀ h, mul_comm]
    exact (mul_le_mul_of_nonneg_right a hp).trans (by linarith [Real.add_one_le_exp (x.im * L p)])
  have deriv : ∀ᵐ p ∂μ, ∀ x ∈ Metric.ball z (z.im / 2),
      HasDerivAt (fun w => phase L w p) (D x p) x := by
    refine .of_forall fun p x _ => ?_
    simpa only [phase, D, one_mul] using ((hasDerivAt_id' x).mul_const (I * L p)).cexp
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le h
    (.of_forall m) int dm major (integrable_const _) deriv).2.differentiableAt).differentiableWithinAt

theorem uniqueness {T : Theory} (h : SYM T) {a b : T.H} {d : E4}
    (causal : ∀ p ∈ forwardCone, 0 ≤ d 0 * p 0 - ∑ k : Fin 3, d k.succ * p k.succ)
    (hr : 0 < r) (hz : ∀ s : ℝ, |s-c| < r → ⟪a, T.U.trans (s • d) b⟫_ℂ = 0) :
    ∀ s : ℝ, ⟪a, T.U.trans (s • d) b⟫_ℂ = 0 := by
  let L := fun p : E4 => d 0 * p 0 - ∑ k : Fin 3, d k.succ * p k.succ
  choose μ fin support ch using Proof.VectorMeasure Proof.SymbolBound T.H T.U h.spectrum
  have reg (v : T.H) :
      ContinuousOn (fun z => ∫ p, phase L z p ∂μ v) cl ∧
      DifferentiableOn ℂ (fun z => ∫ p, phase L z p ∂μ v) op := by
    letI := fin v
    have co : ∀ᵐ p ∂μ v, p ∈ forwardCone := by rw [ae_iff]; exact support v
    exact regular (by unfold L; fun_prop) (co.mono causal)
  let f := fun z => GoT.BorelCalculus.B μ (phase L z) a b
  have fc : ContinuousOn f cl := by
    unfold f GoT.BorelCalculus.B
    exact continuousOn_const.mul (((((reg _).1.add (continuousOn_const.mul (reg _).1))).add
      (continuousOn_const.mul (reg _).1)).add (continuousOn_const.mul (reg _).1))
  have fd : DifferentiableOn ℂ f op := by
    unfold f GoT.BorelCalculus.B
    exact (differentiableOn_const _).mul (((((reg _).2.add ((differentiableOn_const _).mul (reg _).2))).add
      ((differentiableOn_const _).mul (reg _).2)).add ((differentiableOn_const _).mul (reg _).2))
  have key (s : ℝ) : f s = ⟪a, T.U.trans (s • d) b⟫_ℂ := by
    have char : phase L s = character (s • d) := by
      funext p
      unfold phase character L
      simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub, ofReal_mul]
      congr 1
      ring
    unfold f
    rw [char, GoT.BorelCalculus.B_char ch]
  intro s
  rw [← key]
  exact from_interval fc fd hr (fun x hx => (key x).trans (hz x hx)) s
    ⟨by simp, by simpa using Real.pi_pos.le⟩

end SectorGap.Line

#print axioms SectorGap.Line.uniqueness
