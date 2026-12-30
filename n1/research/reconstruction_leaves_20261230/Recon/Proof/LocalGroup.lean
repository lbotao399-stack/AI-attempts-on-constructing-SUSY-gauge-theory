import Recon.Stmt.Poincare
import Recon.Proof.LocalGroupFlow
import Recon.Proof.LocalGroupBound

/-! # The node `LocalGroup`

The derivatives of `v i` at `s` form an analytic jet (`LocalGroupSmooth`, `LocalGroupBound`). These jets have a unitary group `u`
(`LocalGroupFlow`) with `d/dt u t (v i s) = -i u t (v i' s)`. This is the Cauchy–Riemann equation for `u t (v i s)` as a function of `t + is`. -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex

namespace Recon

/-- The Cauchy–Riemann equation gives a complex derivative. -/
theorem Jet.holomorphic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u : ℝ → H ≃ₗᵢ[ℂ] H} (add : ∀ s t v, u (s + t) v = u s (u t v))
    (cont : ∀ v, Continuous fun t => u t v) {v : ℝ → H} {w : H} {z : ℂ} (hv : HasDerivAt v w z.im)
    (hu : HasDerivAt (fun t => u t (v z.im)) (-(I • w)) 0) : HasDerivAt (fun z : ℂ => u z.re (v z.im)) (-(I • u z.re w)) z := by
  have im : (fun y : ℂ => y.im - z.im) =O[𝓝 z] fun y => y - z := .of_bound 1 (.of_forall fun y => by
    rw [one_mul, ← sub_im]; exact abs_im_le_norm _)
  have re : (fun y : ℂ => y.re - z.re) =O[𝓝 z] fun y => y - z := .of_bound 1 (.of_forall fun y => by
    rw [one_mul, ← sub_re]; exact abs_re_le_norm _)
  have a := ((hasDerivAt_iff_isLittleO.1 hv).comp_tendsto (continuous_im.tendsto z)).trans_isBigO im
  have b : (fun y : ℂ => (y.im - z.im) • (u y.re w - u z.re w)) =o[𝓝 z] fun y => y - z := by
    have : Tendsto (fun y : ℂ => u y.re w - u z.re w) (𝓝 z) (𝓝 0) := by
      simpa using (((cont w).comp continuous_re).tendsto z).sub_const (u z.re w)
    simpa using (im.norm_right.smul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 this)).congr_right fun y => mul_one _
  have d : HasDerivAt (fun t => u t (v z.im)) (u z.re (-(I • w))) z.re := by
    have h1 : HasDerivAt (fun t => u (t - z.re) (v z.im)) (-(I • w)) z.re := HasDerivAt.comp_sub_const z.re z.re (by rwa [sub_self])
    have h2 := ((u z.re).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt z.re h1
    refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change _ = u z.re (u (t - z.re) (v z.im))
    rw [← add, add_sub_cancel]
  have c := ((hasDerivAt_iff_isLittleO.1 d).comp_tendsto (continuous_re.tendsto z)).trans_isBigO re
  have a' : (fun y : ℂ => u y.re (v y.im - v z.im - (y.im - z.im) • w)) =o[𝓝 z] fun y => y - z :=
    (a.norm_left.congr_left fun y => ((u y.re).norm_map _).symm).of_norm_left
  rw [hasDerivAt_iff_isLittleO]
  refine ((a'.add b).add c).congr_left fun y => ?_
  have e : (y - z) • -(I • u z.re w) = (y.im - z.im) • u z.re w - (y.re - z.re) • I • u z.re w := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← sub_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1
    apply Complex.ext <;> simp
  have hr (t : ℝ) (r : ℝ) (x : H) : u t (r • x) = r • u t x := by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [Function.comp, map_sub, map_neg, map_smul, hr]
  rw [e]
  module

/-- **The node `LocalGroup`.** -/
theorem localGroup : LocalGroup := by
  intro H _ _ _ ι J v hJ hd hdep hsm
  have g (i) : Jet.Good (J i) (v i) := ⟨fun s hs s' hs' t ht t' ht' => hdep i i s hs s' hs' t ht t' ht', hsm i⟩
  choose V V0 hV using fun i => (g i).exists_seq (hJ i).1
  have dep (i j) : Jet.Dep (J i) (J j) (V i 0) (V j 0) := by
    rw [V0, V0]; exact fun s hs s' hs' t ht t' ht' => hdep i j s hs s' hs' t ht t' ht'
  obtain ⟨u, add, cont, der⟩ := Jet.exists_flow (B := {a | ∃ i, ∃ s ∈ J i, a = fun n => V i n s})
    (by
      rintro _ ⟨i, s, hs, rfl⟩ _ ⟨j, t, ht, rfl⟩
      exact Jet.jets_sym (hJ i).1 (hJ j).1 (hV i) (hV j) (dep i j) hs ht)
    (by rintro _ ⟨i, s, hs, rfl⟩; exact Jet.jets_analytic (hJ i).1 (hV i) (dep i i) hs)
    (hd.mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, 0, (hJ i).2.2, rfl⟩, by simp only [V0]⟩)))
  refine ⟨⟨u, add, cont⟩, fun i z hz => ?_⟩
  have h1 := hV i 0 z.im hz
  have h2 := der _ ⟨i, z.im, hz, rfl⟩
  simp only [V0, zero_add] at h1 h2
  exact (Jet.holomorphic add cont h1 h2).differentiableAt.differentiableWithinAt

example : LocalGroup := localGroup

end Recon
