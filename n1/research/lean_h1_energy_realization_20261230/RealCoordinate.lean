import RealSeries

/-!
# Reading back each summand and excluding leakage outside the union
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy
variable {T : Theory} {ι : Type} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem coordinate {b : Base T} {s : ι → Set ℝ} (m : ∀ i, MeasurableSet (s i))
    (d : ∀ ⦃i j⦄, i ≠ j → Disjoint (s i) (s j))
    {x : ι → T.H} (law : ∀ i, marginal b (x i) = ν.restrict (s i)) (i : ι) :
    proj b (s i) (∑' j, x j) = x i := by
  rw [(proj b (s i)).map_tsum (summable m d law)]
  refine (tsum_eq_single i ?_).trans (on_window (m i) (law i))
  intro j e
  apply proj_zero b (m i)
  rw [law j,Measure.restrict_apply (m i),disjoint_iff_inter_eq_empty.mp (d e.symm),measure_empty]

theorem no_leak [Countable ι] {b : Base T} {s : ι → Set ℝ} (m : ∀ i, MeasurableSet (s i))
    (d : ∀ ⦃i j⦄, i ≠ j → Disjoint (s i) (s j))
    {x : ι → T.H} (law : ∀ i, marginal b (x i) = ν.restrict (s i)) :
    marginal b (∑' i, x i) (⋃ i, s i)ᶜ = 0 := by
  let v := (⋃ i, s i)ᶜ
  have h : MeasurableSet v := (MeasurableSet.iUnion m).compl
  have z (i : ι) : proj b v (x i) = 0 := by
    apply proj_zero b h
    have e : Disjoint v (s i) := disjoint_left.mpr fun _ a t => a (mem_iUnion_of_mem i t)
    rw [law i,Measure.restrict_apply h,disjoint_iff_inter_eq_empty.mp e,measure_empty]
  have l := window_norm b v h (∑' i, x i)
  rw [(proj b v).map_tsum (summable m d law)] at l
  simp only [z,tsum_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at l
  haveI := finite b (∑' i, x i)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  rw [ENNReal.toReal_zero]
  exact l.symm

#print axioms GoT.Realization.coordinate
#print axioms GoT.Realization.no_leak
end GoT.Realization
