import ChargeLimit.AnnErrors
import ChargeLimit.AnnPoint
import ChargeLimit.AnnHomogeneous

/-! The homogeneous midpoint error, including cells that cross the unit sphere. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

def shell (N : ℕ+) := region (2*(N.val:ℝ))

def clipped (N : ℕ+) (i j : Fin 4) := (shell N).indicator (lead i j)

lemma clip_bound (N : ℕ+) (i j : Fin 4) (x : Space) :
    |clipped N i j x| ≤ 48 := by
  by_cases he : x ∈ shell N
  · rw [clipped,Set.indicator_of_mem he]
    exact bounded (mem.mp he).1 _ _
  simp [clipped,he]

lemma far (h : x ∈ cell k) (hr : 2 ≤ ‖index k‖) :
    x ∈ shell N ∧ ‖index k‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * ‖index k‖ / 2 := by
  have hu := norm_le_norm_sub_add x (index k)
  have hl := norm_le_norm_sub_add (index k) x
  rw [norm_sub_rev] at hl
  have hn := near h
  exact ⟨⟨by linarith,by linarith [(range k).2]⟩,by linarith,by linarith⟩

lemma scale_region {y : Space} {r : ℝ} (hr : 0 < r)
    (hl : r/2 ≤ ‖y‖) (hu : ‖y‖ ≤ 3*r/2) : (2/r) • y ∈ region 3 := by
  rw [mem,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  constructor <;> field_simp <;> linarith

lemma far_error {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ x ∈ region 3, ∀ y ∈ region 3, |lead i j x - lead i j y| ≤ L * ‖x-y‖)
    (h : x ∈ cell k) (hr : 2 ≤ ‖index k‖) :
    |lead i j (index k) - clipped N i j x| ≤ 32*L*(1/‖index k‖^5) := by
  have hp : 0 < ‖index k‖ := by linarith
  obtain ⟨hx,h₁,h₂⟩ := far h hr
  have hm := he _ (scale_region (y:=index k) hp (by linarith) (by linarith)) _
    (scale_region hp h₁ h₂)
  have hs : 0 < 2/‖index k‖ := by positivity
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,norm_sub_rev] at hm
  rw [clipped,Set.indicator_of_mem hx,homogeneous i j (index k) hs,homogeneous i j x hs,
    ← mul_sub,abs_mul,abs_of_pos (pow_pos hs _)]
  apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
  apply le_trans _ (show (2/‖index k‖)^4 * (L * (2/‖index k‖ * 1)) =
      32*L*(1/‖index k‖^5) by ring).le
  gcongr
  exact near h

end ChargeLimit.Annulus
