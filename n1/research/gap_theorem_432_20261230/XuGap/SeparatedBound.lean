import XuGap.EnergyCompression
import XuGap.TimeTelescope

/-!
# Xu C.1. The separated product bound

Uniform polynomial bounds between energy cutoffs, with a uniform
operator norm tail after any fixed number of extra dyadic scales.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem dyadic_operator_limit {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {f : ℕ → Y} {C : ℝ} (hc : 0 ≤ C) (N : ℕ)
    (h : ∀ j, N ≤ j → dist (f j) (f (j+1)) ≤ C*(1/2)^j) :
    ∃ y, Tendsto f atTop (𝓝 y) ∧ ∀ k : ℕ, dist (f (k+N)) y ≤ 2*C*(1/2)^k := by
  have hstep (k : ℕ) : dist (f (k+N)) (f ((k+1)+N)) ≤ C*(1/2)^k := by
    rw [show k+1+N = k+N+1 by omega]
    refine (h _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hhalf : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
    (f := fun k => f (k+N)) _ _ hhalf hstep)
  refine ⟨y,(tendsto_add_atTop_iff_nat N).mp hy,fun k => ?_⟩
  exact (dist_le_of_le_geometric_of_tendsto _ _ hhalf hstep hy k).trans_eq (by ring)

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C b) (hc : 0 ≤ C)

variable [CompleteSpace H]

theorem PolynomialCost.equal_time (h : PolynomialCost E A)
    (hd : BandDecay E (fun w K => A w (2*K) - A w K)) :
    ∃ (r : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ w n (a : EnergyInput (E w) n), ∃ U : H →L[ℂ] H,
      Tendsto (h.compress w n a) atTop (𝓝 U) ∧ ‖U‖ ≤ M*(1+(n:ℝ))^r ∧
      ∀ k : ℕ, dist (h.compress w n a (k+firstShell n)) U ≤ M*(1+(n:ℝ))^r*(1/2)^k := by
  obtain ⟨p,B,hb,hb'⟩ := h.initial_bound
  obtain ⟨q,F,hf,hf'⟩ := h.shell_bound hd
  refine ⟨max p q,B+2*F,by positivity,?_⟩
  intro w n a
  obtain ⟨U,hu,ht⟩ := dyadic_operator_limit (by positivity : 0 ≤ F*(1+(n:ℝ))^q)
    (firstShell n) (hf' w n a)
  have hp : 1 ≤ 1+(n:ℝ) := by simp
  have hF : 2*(F*(1+(n:ℝ))^q) ≤ 2*F*(1+(n:ℝ))^max p q := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (le_max_right _ _)) (by positivity)
  refine ⟨U,hu,?_,fun k => (ht k).trans (mul_le_mul_of_nonneg_right
    (hF.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) (by positivity)))
    (by positivity))⟩
  have hi := ht 0
  rw [zero_add,pow_zero,mul_one,dist_comm,dist_eq_norm] at hi
  have hB := (hb' w n a).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp (le_max_left p q)) hb)
  rw [add_mul]
  linarith [norm_sub_norm_le U (h.compress w n a (firstShell n))]

include hc in
theorem SeparatedFields.bound (l : List ι) (hl : l.Nodup) :
    ∃ (r : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ w n (a : EnergyInput (E w) n), ∃ U : H →L[ℂ] H,
      ‖U‖ ≤ M*(1+(n:ℝ))^r ∧ ∀ k : ℕ, ∀ v,
      ‖(E w).read n ((S w).word timeLow l (2^(k+firstShell n)) (a.includeBand v)) - U v‖ ≤
        M*(1+(n:ℝ))^r*(1/2)^k * ‖v‖ := by
  have h := (SeparatedFields.word_window S hc timeLow l).full
  obtain ⟨r,M,hm,h'⟩ := h.equal_time (SeparatedFields.shell S hc l hl)
  refine ⟨r,M,hm,?_⟩
  intro w n a
  obtain ⟨U,_,hu,ht⟩ := h' w n a
  refine ⟨U,hu,?_⟩
  intro k v
  have hd := ht k
  rw [dist_eq_norm] at hd
  exact ((h.compress w n a (k+firstShell n)-U).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg v))

end XuGap
