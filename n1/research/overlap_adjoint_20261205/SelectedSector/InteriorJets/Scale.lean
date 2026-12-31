import InteriorJets.Restriction

/-! Use the actual whole-array derivative bound once. Each contracted block has the same derivative rate after division by the Gaussian radius. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    (j : J) {R a b : ℝ} (pr : 0 < R)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (Z : E → ι → ℝ) (x : E) {D : ℝ}
    (dz : ContDiff ℝ K Z) (bz : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k Z x‖ ≤ R * D^k)

include pr dz bz in
theorem block_price (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ K) :
    ‖iteratedFDeriv ℝ k (block coord j R ∘ Z) x‖ ≤ D^k := by
  have h : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast kn
  refine ((block coord j R).norm_iteratedFDeriv_comp_left dz.contDiffAt h).trans ?_
  refine (mul_le_mul (block_norm coord j pr) (bz k hk kn) (norm_nonneg _)
    (inv_nonneg.mpr pr.le)).trans ?_
  rw [inv_mul_cancel_left₀ pr.ne']

include pr dz bz in
theorem cutoff_price {C : ℝ}
    (bound : ∀ i ≤ K, ∀ v : χ → ℝ, ‖iteratedFDeriv ℝ i (fixed a b) v‖ ≤ C)
    (k : ℕ) (hk : k ≤ K) :
    ‖iteratedFDeriv ℝ k (fun y => radial coord (a*R) (b*R) j (Z y)) x‖ ≤
      (k.factorial:ℝ) * C * D^k := by
  have h : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  have e : (fun y => radial coord (a*R) (b*R) j (Z y)) =
      fixed a b ∘ (block coord j R ∘ Z) := funext fun y => scale coord j pr (Z y)
  rw [e]
  refine norm_iteratedFDeriv_comp_le (fixed_smooth.of_le
    (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top)))
    ((block coord j R).contDiff.comp dz) h x (fun i hi => bound i (hi.trans hk) _) ?_
  exact fun i hi hi' => block_price coord j pr Z x dz bz i hi (hi'.trans hk)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.block_price
#print axioms XuGap.InteriorJets.cutoff_price
