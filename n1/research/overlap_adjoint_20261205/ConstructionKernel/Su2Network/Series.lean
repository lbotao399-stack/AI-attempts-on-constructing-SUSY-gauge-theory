import Su2Network.Rows

/-! Absolute matrix series are closed under sums with summable row bounds, independently of volume and of the number of internal matrix indices. -/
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

variable {I J K : Type} [Fintype I] [Fintype J]
  {d : Window} {x : I → Site n} {y : J → Site n}
  {F : K → Chart n → Matrix I J ℂ} {b : K → ℝ} {G : Chart n → Matrix I J ℂ}

theorem Rows.sum (h : ∀ k, Rows d x y (F k) (b k)) (hb : Summable b)
    (hg : ∀ u, Inside d.radius u → HasSum (fun k => F k u) (G u)) :
    Rows d x y G (∑' k, b k) := by
  classical
  choose p hp hl using h
  have hs (i : I) (j : J) : Summable (fun k => p k i j) := by
    refine Summable.of_nonneg_of_le (fun k => (hp k i j).nonneg) (fun k => ?_) hb
    exact (Finset.single_le_sum (f:=p k i) (fun a _ => (hp k i a).nonneg)
      (Finset.mem_univ j)).trans (hl k i)
  refine ⟨fun i j => ∑' k, p k i j,?_,?_⟩
  · intro i j
    refine Expands.sum (F:=fun k u => F k u i j) (fun k => hp k i j) (hs i j) ?_
    intro u hu
    exact (hg u hu).mapL (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  intro i
  rw [← Summable.tsum_finsetSum (f:=fun j k => p k i j) (fun j _ => hs i j)]
  exact (summable_sum (fun j _ => hs i j)).tsum_le_tsum (fun k => hl k i) hb

theorem Rows.finite [Fintype K] (h : ∀ k, Rows d x y (F k) (b k)) :
    Rows d x y (fun u => ∑ k, F k u) (∑ k, b k) := by
  classical
  rw [← tsum_fintype]
  exact Rows.sum h (hasSum_fintype _).summable (fun _ _ => hasSum_fintype _)

omit [Fintype I] in
theorem Rows.finset (s : Finset K) (h : ∀ k ∈ s, Rows d x y (F k) (b k)) :
    Rows d x y (fun u => ∑ k ∈ s, F k u) (∑ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Rows.zero d x y
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

omit [Fintype I] in
theorem Rows.applied [NeZero n] {F : Chart n → Matrix I J ℂ} {b : ℝ} (h : Rows d x y F b)
    {u : Chart n} (hu : Inside d.radius u) (i : I) :
    (∑ j, ‖F u i j‖ * Real.exp (d.rate * length (x i) (y j))) ≤ b := by
  obtain ⟨p,hp,hl⟩ := h
  apply le_trans _ (hl i)
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨R,w,a,hs,hb,hg⟩ := hp i j
  have he := (hg u hu).mul_right (Real.exp (d.rate * length (x i) (y j)):ℂ)
  have ht := d.rate_pos
  have hr := d.radius_pos
  rw [← Complex.norm_of_nonneg (Real.exp_pos _).le,← norm_mul]
  apply le_trans _ hb
  apply he.norm_le_of_bounded hs.hasSum
  intro k
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (monomial_norm _ hr.le hu) (norm_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (endpoints _ _ _)) ht.le)) (Real.exp_pos _).le (by positivity)

end XuGap.Su2Construction.Network
end
