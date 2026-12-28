import D4Bridge.ColumnDecay

/-!
# Building the native data and the uniform column tail

The same index works for all scales at fixed input cutoff and fixed
test. It is chosen directly from a numerical convergent series.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

private theorem tail_test {F : Type*} [PseudoMetricSpace F]
    {a : ℕ → ℕ → F} {M : ℝ}
    (h : ∀ j i : ℕ, dist (a j i) (a (j+1) i) ≤ M / (1+(j:ℝ))^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k → ∀ i, dist (a n i) (a k i) ≤ ε := by
  let r (j : ℕ) := M / (1+(j:ℝ))^2
  have hs : Summable r := by
    have ht := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by norm_num : 1 < 2))
    simpa [r,add_comm, mul_div_assoc] using ht.mul_left M
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hs ε hε
  let N := s.sup id + 1
  have go (n k : ℕ) (hn : N ≤ n) (hnk : n ≤ k) (i : ℕ) :
      dist (a n i) (a k i) ≤ ε := by
    have hd : Disjoint (Finset.Ico n k) s := by
      apply Finset.disjoint_left.mpr
      intro j hj hjs
      have hjn := (Finset.mem_Ico.mp hj).1
      have hjs' : j ≤ s.sup id := Finset.le_sup (f:=id) hjs
      unfold N at hn
      omega
    refine (dist_le_Ico_sum_dist (fun j => a j i) hnk).trans ?_
    refine (Finset.sum_le_sum (s:=Finset.Ico n k) (fun j _ => h j i)).trans ?_
    exact (le_abs_self _).trans (hs _ hd).le
  refine ⟨N, fun n k hn hk i => ?_⟩
  rcases le_total n k with hnk|hkn
  · exact go n k hn hnk i
  · rw [dist_comm]; exact go k n hk hkn i

include he hD in
theorem sample_tail (f : SpaceTest) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i, ‖sample S e D f n m i - sample S e D f k m i‖ ≤ ε := by
  obtain ⟨_,h⟩ := step_rate S e D he hD f m
  simpa only [dist_eq_norm] using tail_test (a:=fun n i => sample S e D f n m i) h ε hε

def blocks (he : ∀ i, 0 < e i) (hD : Raw S e D C p) (f : SpaceTest) : NativeCutBlocks S e where
  data := sample S e D f
  size := sample_size S e D hD f
  left := fun _ => sample_left S e D he hD f le_rfl
  left_nest := fun h => sample_left S e D he hD f h
  right := fun l {_ _} h => sample_right S e D he hD f l h
  tail := sample_tail S e D he hD f

theorem raw_tested (he : ∀ i, 0 < e i) (hD : Raw S e D C p) :
    Tested S e (blocks S e D he hD) D := fun _ _ _ _ => rfl

#print axioms XuGap.NativeSchwartz.sample_tail
#print axioms XuGap.NativeSchwartz.blocks
#print axioms XuGap.NativeSchwartz.raw_tested
end XuGap.NativeSchwartz
