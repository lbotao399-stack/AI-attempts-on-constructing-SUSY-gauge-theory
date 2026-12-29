import XuGap.Sprint78BandBounds

/-!
# Upper and lower control by the same moving receiver
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {A W F P : Submodule ℂ E} {x : ℝ}

theorem regular_lift (W F : Submodule ℂ E) {p : E} (hp : p ∈ P) :
    ∃ u ∈ F ⊓ Wᗮ, pr P u = pr (receiver P F W)ᗮ p := by
  change pr (receiver P F W)ᗮ p ∈ (F ⊓ Wᗮ).map (pr P)
  rw [Sprint26.read_range]
  exact ⟨pr_mem _ _, pr_rest (show receiver P F W ≤ P from inf_le_right) hp⟩

/-- Exact cancellation of the regular plus component, without any inverse. -/
theorem cancellation (P F : Submodule ℂ E) {b : E} (hb : b ∈ W) :
    ∃ y ∈ F, ‖pr F b‖ ≤ ‖y‖ ∧ pr P y = pr (receiver P F W) (pr F b) := by
  obtain ⟨u,hu,e⟩ := regular_lift W F (pr_mem P (pr F b))
  refine ⟨pr F b - u, F.sub_mem (pr_mem F _) hu.1, ?_, ?_⟩
  · have hz : ⟪pr F b,-u⟫_ℂ = 0 := by
      rw [inner_neg_right, pr_symm, pr_self hu.1, (W.mem_orthogonal u).mp hu.2 b hb, neg_zero]
    have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sub_eq_add_neg, sq, sq, a]
    exact le_add_of_nonneg_right (by positivity)
  · rw [map_sub,e, pr_other, sub_sub_cancel, pr_nested (show receiver P F W ≤ P from inf_le_right)]

theorem trial_tilt (hn : 1 ≤ x) (ht : 0 ≤ t) (plus : A ≤ P) (minus : W ≤ Pᗮ)
    (high : ∀ w ∈ Wᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*x*‖pr Fᗮ w‖)
    (low : ∀ p ∈ A, x * ‖pr F p‖ ≤ t * ‖p‖) :
    ∀ p ∈ A, ‖pr (receiver P F W)ᗮ p‖ ≤ 6*t*‖p‖ := by
  intro p hp
  let L := receiver P F W
  have hx : 0 < x := by linarith
  have cp : 0 < 1/(6*x) := by positivity
  have c1 : 1/(6*x) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have reg := regular_floor (F:=F) minus cp c1 (fun v hv => by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact high v hv)
  obtain ⟨u,hu,e⟩ := regular_lift W F (plus hp)
  have ub := reg u hu
  rw [one_div, inv_mul_le_iff₀ (by positivity), e] at ub
  have a := norm_inner_le_norm (𝕜:=ℂ) u (pr F p)
  have eq : ⟪u, pr F p⟫_ℂ = ⟪pr Lᗮ p,p⟫_ℂ := by
    rw [← pr_symm F, pr_self hu.1, ← show pr P u = pr Lᗮ p from e, pr_symm, pr_self (plus hp)]
  rw [eq,pr_inner] at a
  by_cases z : pr Lᗮ p = 0
  · change ‖pr Lᗮ p‖ ≤ _
    rw [z,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr z)
  have b := mul_le_mul_of_nonneg_right ub (norm_nonneg (pr F p))
  have c := mul_le_mul_of_nonneg_left (low p hp) (norm_nonneg (pr Lᗮ p))
  unfold L at *
  linarith only [a,b,c]

theorem receiver_chord [NeZero n] (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    let L := receiver (physicalPlus n) (occupied d.F) (trialMinus n)
    ∀ v : Fields n, ‖pr (trialPlus n) v - pr L v‖ ≤ 6*((1+s.D*s.C)*s.ε)*‖v‖ := by
  let t := (1+s.D*s.C)*s.ε
  have ht : 0 ≤ t := s.shift.2.2.1
  have hcap : t ≤ 1/1024 := s.shift.2.2.2.1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have np : 0 < (n:ℝ) := by linarith
  obtain ⟨six,rank,_,hm,lm,lp⟩ := original_tests s g d q
  obtain ⟨_,⟨k,side⟩,_,_,late,_,_⟩ := g
  have even : Even n := ⟨2*k*K, by rw [side]; ring⟩
  have two := (word_trials s.shift.1 late even d.width).2.1
  have a : t/(n:ℝ) < 1 := (div_lt_one np).mpr (by linarith)
  have b : 0 < 1/(6*(n:ℝ)) := by positivity
  have m := (trial_two_to_six (F:=occupied d.F) two rank a (fun y hy => by
    rw [div_mul_eq_mul_div, le_div_iff₀ np, mul_comm]
    exact lm y hy) b (fun w hw => by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hm w hw)).1
  have c : 0 < 1-(6*t)^2 := by nlinarith
  have e : Real.sqrt (1-(6*t)^2)^2 + (6*t)^2 = 1 := by rw [Real.sq_sqrt c.le]; ring
  exact chord_of_directed (by change 0 ≤ 6*t; positivity) (Real.sqrt_pos.mpr c) e
    (m.trans six.symm).le (trial_tilt hn ht (trial_plus n) (trial_minus n) hm lp)

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.regular_lift
#print axioms XuGap.Sprint78.cancellation
#print axioms XuGap.Sprint78.trial_tilt
#print axioms XuGap.Sprint78.receiver_chord
