import OccupiedCover.HitPrice

/-! Sum each label once with its own cover price. A single bound at the designated fine anchor now applies at every output site. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b H : ℕ}
  {A η : ℝ} {I : Type} {P : I → ℝ}
  (o : Index) (z : Site n) (p : ℕ)
  (x : I → Site (L*n)) (m : I → ℕ) (Y : I → Finset (Site n))

def article (b p : ℕ) (A : ℝ) (y : Finset (Site n)) (t : ℕ) :=
  Real.exp (A*coverNumber b y) * ((t:ℝ)+1)^p

variable (ha : 0 ≤ A) (large : 2*A*(tileCount H:ℝ) ≤ L) (hη : 0 ≤ η)
    (hP : ∀ i, 0 ≤ P i) (base : ∀ i, parent L n o (x i) ∈ Y i)
    (cost : ∀ i, L * coverNumber b (Y i) ≤ tileCount H * (L+m i))
    (price : ∀ u (w : Finset I), (∀ i ∈ w, x i = u) → ∑ i ∈ w, Real.exp (m i) * P i ≤ η)

include ha large hη hP base cost price in
theorem sum_hits (v : Finset I) (hv : ∀ i ∈ v, z ∈ Y i) :
    ∑ i ∈ v, article b p A (Y i) (m i) * P i ≤ hitCost L b H p A η := by
  let c := Real.exp (A*tileCount H) * ((2*(hitRadius L b H:ℝ)+1)^4 * η)
  have hc : 0 ≤ c := by unfold c; positivity
  have shell (t : ℕ) :
      ∑ i ∈ v with m i = t, article b p A (Y i) (m i) * P i ≤ c * moment p t := by
    refine le_trans ?_ (one_shell (P := fun i => Real.exp (m i) * P i) o z p x hη t
      (v.filter (fun i => m i = t)) ?_ price)
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [← (Finset.mem_filter.mp hi).2,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (rate_ge ha large (Nat.pos_of_ne_zero (NeZero.ne L)) (cost i) p) (hP i)
    · intro i hi
      obtain ⟨q,h⟩ := Finset.mem_filter.mp hi
      rw [← h]
      exact hit_anchor o (hv i q) (base i) (cost i)
  rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := v.image m)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine (Finset.sum_le_sum (fun t _ => shell t)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((moments p).sum_le_tsum _ (fun i _ => moment_nn p i)) hc

def hitWeight (b p : ℕ) (A : ℝ) (z : Site n) (y : Finset (Site n)) (t : ℕ) :=
  if z ∈ y then article b p A y t else 0

theorem hitWeight_nn (b p : ℕ) (A : ℝ) (z : Site n) (y : Finset (Site n)) (t : ℕ) :
    0 ≤ hitWeight b p A z y t := by
  unfold hitWeight article
  split <;> positivity

include ha large hη hP base cost price in
theorem weighted_hits (v : Finset I) :
    ∑ i ∈ v, hitWeight b p A z (Y i) (m i) * P i ≤ hitCost L b H p A η := by
  simp only [hitWeight,ite_mul,zero_mul,← Finset.sum_filter]
  exact sum_hits o z p x m Y ha large hη hP base cost price _ (fun _ h => (Finset.mem_filter.mp h).2)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.article
#print axioms XuGap.OccupiedCover.sum_hits
#print axioms XuGap.OccupiedCover.hitWeight
#print axioms XuGap.OccupiedCover.hitWeight_nn
#print axioms XuGap.OccupiedCover.weighted_hits
