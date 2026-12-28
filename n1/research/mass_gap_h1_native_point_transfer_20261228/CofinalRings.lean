import D4Bridge.MovingRings
import D4Bridge.CenterDecay

/-! It suffices to inspect the bands of heights 1, 4, 16, ... . -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)

def CofinalRings (F : Filter ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ,
    RingBounds F (cutOrbit S e D (4^p)) (C*(1+((4^p:ℕ):ℝ))) ∧
    CoarseRings F (cutOrbit S e D (4^p))

theorem fourth_band {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ, n ≤ 4^p ∧ 1+((4^p:ℕ):ℝ) ≤ 4 * (1+(n:ℝ)) := by
  obtain ⟨k,hk,hu⟩ := exists_nat_pow_near (show (1:ℝ) ≤ n by exact_mod_cast hn)
    (by norm_num : (1:ℝ) < 4)
  refine ⟨k+1,?_,?_⟩
  · exact_mod_cast hu.le
  · push_cast
    rw [pow_succ]
    linarith

variable {K : ℝ} {b : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D K b)
include he hD in
theorem cofinal_sample {F : Filter ℕ} (h : CofinalRings S e D F) (f : SpaceTest) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ᶠ i in F,
      ‖sample S e D f n n i‖ ≤ A*(1+(n:ℝ)) := by
  obtain ⟨C,hC,h⟩ := h
  let g := 2*((∫ x, ‖f x‖)*C + sixMass f*C + 1)
  have hg : 0 ≤ g := by
    have hl : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
    have := six_nonneg f
    unfold g
    positivity
  refine ⟨g*4,by positivity,fun n hn => ?_⟩
  obtain ⟨p,hnp,hp⟩ := fourth_band hn
  have hz := coarse_center (fun i => (cut_transfer S e D he (4^p) i).some) (h p).2
  filter_upwards [sample_linear S e D he (4^p) hC (h p).1 hz f] with i hi
  rw [mul_assoc]
  exact (below_square S e D he hD f n n _ i hnp hnp).trans
    (hi.trans (mul_le_mul_of_nonneg_left hp hg))

include he hD in
theorem cofinal_square {U : Ultrafilter ℕ} (h : CofinalRings S e D (U : Filter ℕ)) :
    SquareOrder S e D U :=
  fun f _ => cofinal_sample S e D he hD h f

#print axioms XuGap.NativeSchwartz.CofinalRings
#print axioms XuGap.NativeSchwartz.fourth_band
#print axioms XuGap.NativeSchwartz.cofinal_sample
#print axioms XuGap.NativeSchwartz.cofinal_square
end XuGap.NativeSchwartz
