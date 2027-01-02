import Su2Network.Span

/-! A fixed link pays no volume factor. The distance from the trace slot to that link is already included in the charged walk. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem global_charge (d : Window) (x : Site n) (w : List (Label n)) (z : ℂ) :
    ‖z‖ * toll d (encode w) ≤ price d x x w z := by
  have hr := d.radius_pos
  have ht := d.rate_pos
  rw [price,toll,decode,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by simp only [encode]; positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul (by linarith) (Nat.cast_le.mpr (extent_le w x))
    (by positivity) ht.le)

theorem root_charge [NeZero n] (d : Window) (a : Label n) (x : Site n) (w : List (Label n)) (z : ℂ) :
    ‖z‖ * marked d a (encode w) ≤
      Real.exp (-(d.rate / 2) * length a.1.1 x) * price d x x w z := by
  have hr := d.radius_pos
  have ht := d.rate_pos
  rw [marked,decode]
  split
  next hw =>
    rw [price,toll,decode,← mul_assoc,mul_left_comm (Real.exp _) (‖z‖ * _),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by simp only [encode]; positivity)
    apply Real.exp_le_exp.mpr
    have hh : (length a.1.1 x : ℝ) ≤ walk x w x := by
      rw [flip]
      exact_mod_cast to_mark x x hw
    have he : (extent w:ℝ) ≤ walk x w x := Nat.cast_le.mpr (extent_le _ _)
    nlinarith
  rw [mul_zero]
  exact mul_nonneg (Real.exp_pos _).le (price_nonneg _ _ _ _ _)

/-- Before collecting identical ordered monomials, term multiplicities and paths may be arbitrary. -/
structure Expansion (d : Window) (F : Chart n → ℂ) (b c : ℝ) where
  I : Type
  index : I → Words n
  coeff : I → ℂ
  full : Summable (fun i => ‖coeff i‖ * toll d (index i))
  volume : ∑' i, ‖coeff i‖ * toll d (index i) ≤ b
  root : ∀ a, (∑' i, ‖coeff i‖ * marked d a (index i)) ≤ c
  eval : ∀ u, Inside d.radius u →
    HasSum (fun i => coeff i * monomial (letters (index i)) u) (F u)

theorem marked_le (d : Window) (a : Label n) (w : Words n) : marked d a w ≤ toll d w := by
  unfold marked
  split
  · exact le_rfl
  exact (toll_pos _ _).le

variable {I : Type} {d : Window} {b c : ℝ} {F : Chart n → ℂ}

theorem marked_sum (E : Expansion d F b c) (a : Label n) :
    Summable (fun i => ‖E.coeff i‖ * marked d a (E.index i)) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (marked_nonneg _ _ _))
    (fun _ => mul_le_mul_of_nonneg_left (marked_le _ _ _) (norm_nonneg _)) E.full

theorem sum_fee {J : I → Type} [Fintype I] {p q : (i : I) → J i → ℝ} {K k : I → ℝ}
    (hp : ∀ i, Summable (p i)) (hk : ∀ i, ∑' j, p i j ≤ K i) (h : ∀ i, 0 ≤ k i)
    (hn : ∀ i j, 0 ≤ q i j) (hq : ∀ i j, q i j ≤ k i * p i j) :
    Summable (fun w : Σ i, J i => q w.1 w.2) ∧
    (∑' w : Σ i, J i, q w.1 w.2) ≤ ∑ i, k i * K i := by
  have hs (i) := Summable.of_nonneg_of_le (hn i) (hq i) ((hp i).mul_left (k i))
  have ht : Summable (fun w : Σ i, J i => q w.1 w.2) :=
    (summable_sigma_of_nonneg (fun w => hn w.1 w.2)).mpr ⟨hs,(hasSum_fintype _).summable⟩
  refine ⟨ht,?_⟩
  rw [ht.tsum_sigma,tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  apply ((hs i).tsum_le_tsum (hq i) ((hp i).mul_left _)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hk i) (h i)

end XuGap.Su2Construction.Network
end
