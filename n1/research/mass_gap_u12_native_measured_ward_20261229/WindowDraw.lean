import XuGap.WindowSlice
import XuGap.WindowShuffle

/-!
# Removing the high part on a single draw

The grid belongs to the draw. Entries live on whole heights and masks can
depend on both of the ordered positions. A change of either end may be
estimated before making the choice of masks.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

structure Reading (I R E : Type*) [NormedField R] [AddCommGroup E] [Module R E] where
  T : I → E →ₗ[R] E
  b : I → I → R
  x : E
  ω : E →ₗ[R] R

structure Display (I H R : Type*) where
  grid : Finset H
  w : I → I → H → R
  actual : I → I → H → R
  refLine : I → I → H → R

variable {I H R E : Type*} [NormedField R] [AddCommGroup E] [Module R E]

def Reading.full (D : Reading I R E) (l : List I) := D.ω (packet D.T D.b l D.x)

def Reading.low (D : Reading I R E) (S : Display I H R) :=
  cut D.T D.b D.x D.ω (fun i j => line S.grid (S.w i j) (S.actual i j))

/-- Two costs for the same uncut reading. The first is uniform on every
draw, the second may use the gauge probability after integration. -/
def Reading.envelope (D : Reading I R E) (l : List I) (K W : ℝ) : Prop :=
  ∀ k, List.Sublist k l → ‖D.full k‖ ≤ K ∧ ‖D.full k‖ ≤ W

/-- Weighted absolute sums. The error can in particular come from
total variation before masking. -/
structure Display.Bounds (S : Display I H R) (M e δ : ℝ) : Prop where
  actual : ∀ i j, (∑ c ∈ S.grid, ‖S.w i j c‖ * ‖S.actual i j c‖) ≤ M
  refLine : ∀ i j, (∑ c ∈ S.grid, ‖S.w i j c‖ * ‖S.refLine i j c‖) ≤ δ
  variation : ∀ i j, (∑ c ∈ S.grid, ‖S.w i j c‖ * ‖S.actual i j c - S.refLine i j c‖) ≤ e

theorem two_ends (s : Finset H) (w x y z : H → R) {A B L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ c ∈ s, ‖w c‖ ≤ L)
    (hx : (∑ c ∈ s, ‖x c-y c‖) ≤ A) (hy : (∑ c ∈ s, ‖y c-z c‖) ≤ B) :
    (∑ c ∈ s, ‖w c‖ * ‖x c-z c‖) ≤ L*(A+B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hx hy) hL)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc =>
    mul_le_mul (hw c hc) (norm_sub_le_norm_sub_add_norm_sub (x c) (y c) (z c))
      (norm_nonneg _) hL

theorem weighted_difference (s : Finset H) (w x y : H → R) :
    ‖line s w x - line s w y‖ ≤ ∑ c ∈ s, ‖w c‖ * ‖x c-y c‖ := by
  have h : line s w x - line s w y = line s w (fun c => x c - y c) := by
    simp only [line, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  exact line_norm _ _ _

/-- Coefficients for the error on the changed ends and the small
reference contribution respectively. -/
def expense (n : ℕ) (M K : ℝ) := 2^n * (price M n * K)
def small (n : ℕ) (δ : ℝ) := 2^n * (price 1 n * δ)

theorem draw_reduction (D : Reading I R E) (S : Display I H R) (l : List I)
    {M K e W δ : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h : S.Bounds M e δ) (u : D.envelope l K W) :
    ‖D.low S l - D.full l‖ ≤ expense l.length M K * e + small l.length δ * W := by
  have q := cut_reduction D.T D.b D.x D.ω
    (fun i j => line S.grid (S.w i j) (S.actual i j))
    (fun i j => line S.grid (S.w i j) (S.refLine i j))
    l (zero_le_one.trans hM) he hδ hδ'
    (fun i j => (line_norm _ _ _).trans (h.actual i j))
    (fun i j => (line_norm _ _ _).trans ((h.refLine i j).trans (hδ'.trans hM)))
    (fun i j => (weighted_difference _ _ _ _).trans (h.variation i j))
    (fun i j => (line_norm _ _ _).trans (h.refLine i j))
    (fun k hk => (u k hk).1) (fun k hk => (u k hk).2)
  refine q.trans_eq ?_
  unfold expense small
  ring

#print axioms XuGap.Measured.Window.Reading
#print axioms XuGap.Measured.Window.Display
#print axioms XuGap.Measured.Window.Reading.full
#print axioms XuGap.Measured.Window.Reading.low
#print axioms XuGap.Measured.Window.Reading.envelope
#print axioms XuGap.Measured.Window.Display.Bounds
#print axioms XuGap.Measured.Window.two_ends
#print axioms XuGap.Measured.Window.weighted_difference
#print axioms XuGap.Measured.Window.expense
#print axioms XuGap.Measured.Window.small
#print axioms XuGap.Measured.Window.draw_reduction

end XuGap.Measured.Window
