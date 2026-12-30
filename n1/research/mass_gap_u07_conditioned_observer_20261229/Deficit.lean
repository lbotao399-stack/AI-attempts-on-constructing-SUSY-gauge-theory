import PairObserver.Stage
import PairObserver.Integrate

/-! One sum covers the worst lost norm on any chosen low plane of each occupied subset. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Finset
variable {F : Fine n →ₗ[ℂ] Fine n} {A S : ℝ}
variable [Fintype L] {b : Bool} {v : Finset L → ℝ}

omit [Fintype L] in
theorem Support.deficit {I : Finset L}
    (H : Support U m h ε B F C I) (x : Fine n)
    (hx : ‖x‖ ≤ 1) (g : kineticLow C I q x)
    (he : 0 ≤ ε) (hq : 0 ≤ q) :
    h^2 * ‖invisible B x‖^2 ≤ 2*ε*h^2 + 2*(m^2+q)*(C.price I)^2 := by
  have a := H.observe _ _ le_rfl x g
  unfold sees yieldFactor at a
  have c := congrArg (fun z : ℝ => h^2*z) (split_norm B x)
  have d := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ 2*ε*h^2 + 2*(m^2+q)*(C.price I)^2 by positivity)
  dsimp only at c
  linarith! only [a,c,d]

theorem Catalog.average (e f : ℝ) (hf : 0 ≤ f)
    (h : ∀ I ∈ classOfSize L b, 0 < p I → v I ^ 2 ≤ e + f*(C.price I)^2) :
    m * sumSq b p v ≤ e*(m * total p b) + f * envelope b p m R := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (C.all b) hf))
  rw [mul_left_comm e, mul_left_comm f,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ C.mass.le
  rw [total,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rcases (C.pos i).eq_or_lt with t|t
  · simp [← t]
  exact (mul_le_mul_of_nonneg_left (h i hi t) t.le).trans_eq (by ring)

theorem Catalog.deficit_sum (he : 0 ≤ ε) (hq : 0 ≤ q)
    (a : ∀ I ∈ classOfSize L b, 0 < p I →
      Support U m h ε B F C I ∧
      ∃ x, ‖x‖ ≤ 1 ∧ kineticLow C I q x ∧ |v I| ≤ |h| * ‖invisible B x‖) :
    m * sumSq b p v ≤ (2*ε*h^2)*(m * total p b) +
      2*(m^2+q) * envelope b p m R := by
  refine C.average _ _ (by positivity) ?_
  intro I hi hp
  obtain ⟨r,x,hx,g,le⟩ := a I hi hp
  have w := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs,mul_pow,sq_abs] at w
  exact w.trans (r.deficit C x hx g he hq)

#print axioms PairObserver.Support.deficit
#print axioms PairObserver.Catalog.average
#print axioms PairObserver.Catalog.deficit_sum

end PairObserver
end
