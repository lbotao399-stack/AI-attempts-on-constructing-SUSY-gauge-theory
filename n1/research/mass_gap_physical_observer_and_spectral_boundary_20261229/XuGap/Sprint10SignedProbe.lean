import XuGap.Sprint10APExchange
import XuGap.Sprint10WilsonProbe
import XuGap.Sprint10FourierDefect
import XuGap.Sprint10EndpointCollar
import XuGap.Sprint10LabelTransport

/-!
Signed sum for a physical mass polynomial, with the near response
retained exactly. This module also tests joint import of the proof packet.
-/

noncomputable section
namespace XuGap.Sprint10
open Finset
open scoped Real
variable {ι : Type*} [DecidableEq ι]

def massive (x : ℝ) (h : ι → ℝ → ℝ) (j : ι) (u : ℝ) :=
  x + (1-x) * h j u

def marked (s : Finset ι) (x : ℝ) (h b : ι → ℝ → ℝ) (u : ℝ) :=
  ∑ j ∈ s, weight s (massive x h) (fun v => 1 - h j v) (b j) j u

def localChange (s : Finset ι) (x : ℝ) (h b : ι → ℝ → ℝ) (v db θ : ι → ℝ) (t : ℝ) :=
  ∑ j ∈ s, ((db j * (1 - h j t) + b j t * (-v j)) *
    (∏ l ∈ s.erase j, massive x h l t) +
    b j t * (1 - h j t) *
      near s (fun k => massive x h k t) (fun k => (1-x)*v k) θ j)

/-- h is the squared singular height. The signed factor multiplying
the common trace is the original marked sum. -/
theorem marked_change (s : Finset ι) (x : ℝ) (h b : ι → ℝ → ℝ) (v db θ : ι → ℝ)
    (t : ℝ) (hh : ∀ j ∈ s, HasDerivAt (h j) (v j) t)
    (hb : ∀ j ∈ s, HasDerivAt (b j) (db j) t)
    (hz : ∀ j ∈ s, massive x h j t = 0 → θ j = 0)
    (ho : ∀ j ∈ s, b j t * θ j = 0) :
    HasDerivAt (marked s x h b)
      (localChange s x h b v db θ t +
        marked s x h b t * far s (fun k => massive x h k t) (fun k => (1-x)*v k) θ) t := by
  have ha : ∀ j ∈ s, HasDerivAt (massive x h j) ((1-x)*v j) t :=
    fun j hj => ((hh j hj).const_mul (1-x)).const_add x
  unfold localChange marked
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum fun j hj =>
    weight_deriv s (massive x h) (fun k => (1-x)*v k) θ (fun u => 1 - h j u)
      (b j) t (-v j) (db j) j hj ha ((hh j hj).const_sub 1) (hb j hj) hz (ho j hj)

/-- The signed far remainder after subtracting the exact near response.
The defect is kept explicit to distinguish an adjoint twist from a
scalar twist. It need not be small on an arbitrary admitted field. -/
theorem signed_remainder (s : Finset ι) (x : ℝ) (h b : ι → ℝ → ℝ) (v db θ : ι → ℝ)
    (t : ℝ) (hh : ∀ j ∈ s, HasDerivAt (h j) (v j) t)
    (hb : ∀ j ∈ s, HasDerivAt (b j) (db j) t)
    (hz : ∀ j ∈ s, massive x h j t = 0 → θ j = 0)
    (ho : ∀ j ∈ s, b j t * θ j = 0)
    (k : ℕ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hp : Function.Periodic (F 0) (2 * π))
    (hd : ∀ j ≤ k, ∀ y, HasDerivAt (F j) (F (j + 1) y) y)
    (hm : ∀ y, |F (k + 1) y| ≤ M) :
    |deriv (marked s x h b) t - localChange s x h b v db θ t| ≤
    |marked s x h b t| * (π ^ k * M +
      |far s (fun j => massive x h j t) (fun j => (1-x)*v j) θ - F 1 0|) := by
  have hc := twist_cancellation k F _ M (by positivity) hp hd hm 0
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hc
  rw [(marked_change s x h b v db θ t hh hb hz ho).deriv, add_sub_cancel_left, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans _ (add_le_add hc le_rfl)
  simpa using abs_add_le (F 1 0)
    (far s (fun j => massive x h j t) (fun j => (1-x)*v j) θ - F 1 0)

end XuGap.Sprint10
#print axioms XuGap.Sprint10.marked_change
#print axioms XuGap.Sprint10.signed_remainder
