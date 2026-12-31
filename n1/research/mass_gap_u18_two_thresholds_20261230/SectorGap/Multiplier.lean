import Recon.Proof.AnalyticMoment

/-!
# A bound for an analytic multiplier, also at common zeros

The two functions obey a Schur bound. Only the first one must
have a quantitative witness. The common Blaschke factors are
removed from both functions with no change in their bounds.
-/

noncomputable section
open Metric Set Filter Recon.Moment
open scoped ComplexConjugate Topology
namespace SectorGap.Multiplier

theorem peel_one {a : ℂ} (ha : ‖a‖ < 1) {f g : ℂ → ℂ}
    (hf : Schur f) (dg : DifferentiableOn ℂ g (ball 0 1))
    (e : ∀ z ∈ ball (0 : ℂ) 1, f z = factor a z * g z) : Schur g := by
  have mem : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
  obtain ⟨b,hb,eq⟩ := extractZero f hf a mem (by simp [e a mem,factor])
  have away (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (ne : z ≠ a) : g z = b z :=
    mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr ne)
      (den_ne ha (mem_ball_zero_iff.mp hz))) ((e z hz).symm.trans (eq z hz))
  have here : g a = b a := by
    have c (v : ℂ → ℂ) (dv : DifferentiableOn ℂ v (ball 0 1)) :
        Tendsto v (𝓝[≠] a) (𝓝 (v a)) :=
      (dv.differentiableAt (isOpen_ball.mem_nhds mem)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (c g dg) (c b hb.1) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds mem),
      self_mem_nhdsWithin] with z hz hne
    exact away z hz hne
  refine ⟨dg,fun z hz => ?_⟩
  have e' : g z = b z := by
    by_cases h : z = a
    · exact h.symm ▸ here
    · exact away z hz h
  rw [e']
  exact hb.2 z hz

theorem peel {ι : Type*} (s : Finset ι) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g (ball 0 1)) :
    ∀ {f : ℂ → ℂ}, Schur f →
      (∀ z ∈ ball (0 : ℂ) 1, f z = (∏ i ∈ s, factor (a i) z) * g z) → Schur g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f hf eq
    refine ⟨dg,fun z hz => ?_⟩
    have e : f z = g z := by simpa using eq z hz
    rw [← e]
    exact hf.2 z hz
  | @insert i s hi ih =>
    intro f hf eq
    let b (z : ℂ) := (∏ j ∈ s, factor (a j) z) * g z
    have d : DifferentiableOn ℂ b (ball 0 1) := by
      refine DifferentiableOn.mul (DifferentiableOn.finset_prod fun j _ => ?_) dg
      unfold factor
      exact DifferentiableOn.div (by fun_prop) (by fun_prop)
        fun z hz => den_ne (ha j) (mem_ball_zero_iff.mp hz)
    have eb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : f z = factor (a i) z * b z := by
      rw [eq z hz,Finset.prod_insert hi,mul_assoc]
    exact ih (peel_one (ha i) hf d eb) (fun _ _ => rfl)

theorem control {f g h : ℂ → ℂ} (hf : Schur f) (hg : Schur g)
    (dh : DifferentiableOn ℂ h (ball 0 1))
    (eq : ∀ z ∈ ball (0 : ℂ) 1, g z = h z * f z)
    (p : f 0 ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖h z‖ ≤ Real.exp (3 * -Real.log ‖f 0‖) := by
  obtain ⟨q,a,k,sk,b,fk,nz,_,ge⟩ := factorization f hf p
  have s : Schur (fun w => h w * k w) := by
    refine peel Finset.univ a (fun i => by linarith [b i]) (dh.mul sk.1) hg (fun w hw => ?_)
    rw [eq w hw,fk w hw]
    exact mul_left_comm _ _ _
  have bp : z ∈ closedBall (0 : ℂ) (1 / 3) := mem_closedBall_zero_iff.mpr hz
  have hp := harnack k sk nz z bp
  have h0 := Real.log_le_log (norm_pos_iff.mpr p) ge
  have l : -Real.log ‖k z‖ ≤ 3 * -Real.log ‖f 0‖ := by linarith
  have m : ‖h z‖ * ‖k z‖ ≤ 1 := by
    rw [← norm_mul]
    exact s.2 z (mem_ball_zero_iff.mpr (by linarith))
  have pos : 0 < ‖k z‖ := norm_pos_iff.mpr (nz z (mem_closedBall_zero_iff.mpr (by linarith)))
  apply le_trans ((le_div_iff₀ pos).mpr m)
  rw [one_div,← Real.exp_log pos,← Real.exp_neg]
  exact Real.exp_le_exp.mpr l

end SectorGap.Multiplier

#print axioms SectorGap.Multiplier.peel_one
#print axioms SectorGap.Multiplier.peel
#print axioms SectorGap.Multiplier.control
