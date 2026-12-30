import XuGap.SharpSeaSpace
import XuGap.SharpSeaRow
import XuGap.SeaSkew

/-!
# Two exact endpoints, retaining the original contact convention

This first step does not mention an observer. The two transports can
be different. Equality is tested at one actual squared height at a time.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (u v : Slot n → ℂ) (T : Fine n →ₗ[ℂ] Fine n)
    (t : ℝ) (h : ∀ x, kinetic U x = (t:ℂ) • x → T x = x)

include ha h

theorem pull_slice : pull T u ᵥ* H.P t = u ᵥ* H.P t := by
  have he (x : Slot n → ℂ) :
      pull T u ⬝ᵥ (H.P t *ᵥ x) = u ⬝ᵥ (H.P t *ᵥ x) := by
    let y := Matrix.toEuclideanLin (H.P t) (vec x)
    change pull T u ⬝ᵥ coords y = u ⬝ᵥ coords y
    rw [pull_eval,h y (height_mode U ha H t (vec x))]
  funext i
  have hi := he (Pi.single i 1)
  rwa [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,dotProduct_single,dotProduct_single,
    mul_one,mul_one] at hi

theorem pull_mark_left (m : ℝ) (fine : Bool) :
    marked U H (pull T u) v m fine t = marked U H u v m fine t := by
  simp only [marked,entry,slice,pull_slice U ha H u T t h]

theorem pull_mark (hm : 0 < m) (S : Fine n →ₗ[ℂ] Fine n)
    (hS : ∀ x, kinetic U x = (t:ℂ) • x → S x = x) (fine : Bool) :
    marked U H (pull T u) (pull S v) m fine t = marked U H u v m fine t := by
  rw [pull_mark_left U ha H u _ T t h,marked_skew U ha H hm u (pull S v),
    pull_mark_left U ha H v u S t hS,← marked_skew U ha H hm u v]

#print axioms XuGap.SharpLow.pull_slice
#print axioms XuGap.SharpLow.pull_mark_left
#print axioms XuGap.SharpLow.pull_mark

end XuGap.SharpLow
