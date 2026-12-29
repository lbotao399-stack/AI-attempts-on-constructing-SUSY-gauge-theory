import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
Transverse counting at a tick. Only the selected three coordinates
are restricted, and all intervals are in units of the mesh.
-/

theorem affine_strip {c b x y δ M : ℝ} (positive : 0 < M)
    (size : 1 ≤ M * |c|)
    (first : |c*x-b| ≤ δ) (second : |c*y-b| ≤ δ) :
    |x-y| ≤ 2 * δ * M := by
  have gap : |c| * |x-y| ≤ 2 * δ := by
    rw [← abs_mul, show c*(x-y) = (c*x-b)-(c*y-b) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have h := mul_le_mul_of_nonneg_right size (abs_nonneg (x-y))
  linarith [mul_le_mul_of_nonneg_left gap positive.le]

theorem middle_strip {c b x y δ : ℝ} (hc : 1/4 ≤ c)
    (hx : |c*x-b| ≤ δ) (hy : |c*y-b| ≤ δ) :
    |x-y| ≤ 8 * δ := by
  have h := affine_strip (show (0 : ℝ) < 4 by norm_num)
    (show 1 ≤ 4 * |c| by linarith [le_abs_self c]) hx hy
  linarith

theorem same_line_separation {x y a b θ ϕ : ℝ}
    (agree : |(1-θ)*a + θ*x - ((1-ϕ)*a + ϕ*x)| ≤ y)
    (slope : b ≤ |θ-ϕ|) : b * |x-a| ≤ y := by
  refine (mul_le_mul_of_nonneg_right slope (abs_nonneg _)).trans ?_
  rw [← abs_mul, show (θ-ϕ)*(x-a) =
       (1-θ)*a + θ*x - ((1-ϕ)*a + ϕ*x) by ring]
  exact agree

/-- Distinct fixed anchors cannot have a meeting at an equal
    middle tick up to an error strictly smaller than a quarter
    of their separation. -/
theorem equal_tick {y z x θ b : ℝ} (tick : θ ≤ 3/4)
    (far : 4*b < |y-z|) :
    b < |(1-θ)*y + θ*x - ((1-θ)*z + θ*x)| := by
  rw [show (1-θ)*y + θ*x - ((1-θ)*z + θ*x) = (1-θ)*(y-z) by ring, abs_mul]
  have step := mul_le_mul_of_nonneg_right
    (show 1/4 ≤ |1-θ| by linarith [le_abs_self (1-θ)]) (abs_nonneg (y-z))
  linarith

/-- Use one large transverse axis to distinguish all parallel runs
    even when every short nonray walk is chosen after the ray site. -/
theorem private_index {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (line : α → β)
    (many : t.card < s.card) (inj : Set.InjOn line s) :
    ∃ i ∈ s, line i ∉ t := by
  classical
  by_contra! h
  have sub : s.image line ⊆ t := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact h i hi
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at c
  omega

#print axioms Overlap.Rays.affine_strip
#print axioms Overlap.Rays.middle_strip
#print axioms Overlap.Rays.same_line_separation
#print axioms Overlap.Rays.equal_tick
#print axioms Overlap.Rays.private_index

end Overlap.Rays
