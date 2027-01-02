import SelectedSector.Rapid

/-! The heat maps may act on moving smooth inputs. There is no
required relation between successive regulator heights. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

theorem Rapid.norm {a : ℕ → S.resolution.smooth} {x : S.resolution.smooth}
    (h : Rapid S a x) : Tendsto (fun n => (a n:H)) atTop (𝓝 (x:H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (h 2).const_mul 2
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => S.resolution.norm_bound (a n - x)) ht

theorem heat_contraction {t : ℝ} (ht : 0 < t) (m : ℕ) (x : S.resolution.smooth) :
    S.resolution.pieces.p m (originalWordHeatMap851 S ht x) ≤ S.resolution.pieces.p m x :=
  (actualReadSmooth_p_bound S _ (originalWordHeatBounded851 ht.le) x m).trans
    (mul_le_of_le_one_left (apply_nonneg _ _)
      (S.cost (originalWordHeatBounded851 ht.le) 1 (originalWordHeatUnit851 ht.le)))

theorem Rapid.heat [CompleteSpace H] {a : ℕ → S.resolution.smooth} {x : S.resolution.smooth}
    (h : Rapid S a x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Rapid S (fun n => originalWordHeatMap851 S (originalWordHeatTime_pos851 (k n)) (a n)) x := by
  intro m
  have ht := (h m).add ((originalWordHeatMap_approx851 S x m).comp hk)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun n => ?_) ht
  let A := originalWordHeatMap851 S (originalWordHeatTime_pos851 (k n))
  rw [show A (a n) - x = A (a n - x) + (A x - x) from by
    rw [map_sub]; abel]
  exact (map_add_le_add _ _ _).trans
    (add_le_add_right (heat_contraction (originalWordHeatTime_pos851 (k n)) m (a n-x)) _)

#print axioms XuGap.SelectedSector.Rapid.norm
#print axioms XuGap.SelectedSector.heat_contraction
#print axioms XuGap.SelectedSector.Rapid.heat
end XuGap.SelectedSector
