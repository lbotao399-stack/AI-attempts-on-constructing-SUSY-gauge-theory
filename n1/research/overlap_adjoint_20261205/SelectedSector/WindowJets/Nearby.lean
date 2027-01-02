import WindowJets.Openness

/-! A strict increase of the centered amplitude gives a common open neighborhood for the finite list of derivative orders. Its radius is absent from the centered estimates. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}


open WickJets

theorem nearby {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E → F}
    (p : priced K u D P z) (hd : 0 ≤ D) (hp : 0 ≤ P) (lt : P < Q) :
    ∀ᶠ w in 𝓝 u, priced K w (D+1) Q z := by
  have e : ∀ᶠ w in 𝓝 u, ∀ i : Fin (K+1), ‖iteratedFDeriv ℝ i.val z w‖ ≤ (D+1)^i.val * Q := by
    apply eventually_all.mpr
    intro i
    have hi : i.val ≤ K := by omega
    have hn : (i.val : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
    have f := (p.1.continuous_iteratedFDeriv hn).norm
    have b := (p.2 i.val hi).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (le_add_of_nonneg_right zero_le_one) _) hp)
    have e := b.trans_lt (mul_lt_mul_of_pos_left lt (by positivity))
    exact (f.continuousAt.eventually (gt_mem_nhds e)).mono fun _ h => le_of_lt h
  filter_upwards [e] with w hw
  exact ⟨p.1,fun i hi => hw ⟨i,by omega⟩⟩

omit [DecidableEq G] in
theorem coordinates {z : E → G → ℝ} (h : ∀ i, priced K u D P (fun w => z w i))
    (hp : 0 ≤ P) (hd : 0 ≤ D) : priced K u D P z := by
  have f : ContDiff ℝ K z := contDiff_pi.mpr fun i => (h i).1
  refine ⟨f,fun i hi => ?_⟩
  have hn : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let p : (G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have e := (iteratedFDeriv ℝ i (p ∘ z) u).le_opNorm x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((h j).2 i hi) (by positivity))
  rw [p.iteratedFDeriv_comp_left f.contDiffAt hn] at e
  rw [show (fun w => z w j) = p ∘ z from rfl,p.iteratedFDeriv_comp_left f.contDiffAt hn]
  exact e

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.nearby
#print axioms XuGap.WindowJets.coordinates
