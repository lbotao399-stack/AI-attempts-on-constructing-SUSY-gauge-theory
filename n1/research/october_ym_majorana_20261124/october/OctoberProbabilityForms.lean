-- SPDX-License-Identifier: Apache-2.0
import YM.Next.UV_STRESS.Layout
import YM.Push.GRID_APPROXIMATION.Picture

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Lattice Cells Wilson Next.UVStress
open scoped BigOperators ComplexOrder

/-- A nonnegative function on the positive half and its exact reflected copy
give a nonnegative weight. Every Wilson reflection test remains positive. -/
theorem positive_reflected_weight {G : Gauge} {n : Side} (K : Cut n)
    {β : ℝ} (hp : Positive G β K) (B : Config G n → ℝ)
    (inside : Interior K.sector (paint B)) (positive : ∀ U, 0 ≤ B U) :
    (∀ U, 0 ≤ B U * B (K.pullC G U)) ∧
    ∀ V : Config G n → ℂ, Interior K.sector V →
      0 ≤ moment β (fun U => ((B U * B (K.pullC G U) : ℝ) : ℂ) *
        (V U * star (V (K.pullC G U)))) := by
  refine ⟨fun U => mul_nonneg (positive U) (positive _),fun V hV => ?_⟩
  have h := hp _ (inside.times hV)
  convert h using 2
  funext U
  simp only [paint, Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- After merging coincident bounded factors in each occupied remote cell,
the original central insertions need only their rooted chessboard budgets. -/
theorem collision_budget {G : Gauge} {n : Side} (T : Tiling n) {β : ℝ}
    (H : Seam G n β) {ι : Type*} [Fintype ι] (a : ι → T.Cell) (ha : Injective a)
    (F : ι → Config G n → ℂ) (localF : ∀ i, Interior (T.chamber 0) (F i))
    (price : ι → ℝ)
    (bound : ∀ i, T.rootTest β (F i) ≤ price i ∨
      (0 ≤ price i ∧ ∀ U, ‖F i U‖ ≤ price i)) :
    ‖moment β (fun U => ∏ i, T.copy (a i) (F i) U)‖ ≤ ∏ i, price i := by
  apply (T.planted H a ha F localF).trans
  apply Finset.prod_le_prod (fun i _ => T.root_nonneg β (F i))
  intro i _
  rcases bound i with rooted | ⟨nonneg,cap⟩
  · exact rooted
  · exact Push.GridApprox.root_sup T β _ (localF i) _ nonneg cap

end YM.OctoberReview
#print axioms YM.OctoberReview.positive_reflected_weight
#print axioms YM.OctoberReview.collision_budget
