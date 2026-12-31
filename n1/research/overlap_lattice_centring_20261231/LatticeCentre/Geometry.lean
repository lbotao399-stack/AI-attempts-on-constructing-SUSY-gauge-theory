import LatticeCentre.Uniform

/-! An integer coarse-lattice shift sends any small patch into a fixed
ball. At a fixed period, only finitely many such shifts are needed. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

theorem cube {a : ℝ} (ha : 0 ≤ a) {x y : E4} (h : ∀ μ, |x μ - y μ| ≤ a) :
    x ∈ Metric.closedBall y (2 * a) := by
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ μ, ‖(x - y) μ‖ ^ 2 ≤ ∑ _μ : Fin 4, a ^ 2 :=
          Finset.sum_le_sum fun μ _ => by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h μ) _
       _ = (2 * a) ^ 2 := by simp; ring

def offset (a : ℝ) (q : Fin 4 → ℤ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => a * q μ

theorem pick {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ S : Finset (Fin 4 → ℤ), ∀ x : E4, (∀ μ, |x μ| ≤ L) →
      ∃ q ∈ S, dist (x + offset a q) 0 ≤ 2 * a := by
  classical
  let Q (x : E4) := fun μ : Fin 4 => -⌊x μ / a⌋
  let low := fun _ : Fin 4 => -⌊L / a⌋
  let high := fun _ : Fin 4 => -⌊-L / a⌋
  refine ⟨Finset.Icc low high, fun x h => ⟨Q x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact fun μ => neg_le_neg (Int.floor_mono (div_le_div_of_nonneg_right (le_trans (le_abs_self _) (h μ)) ha.le))
  · exact fun μ => neg_le_neg (Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (h μ)).1 ha.le))
  · apply Metric.mem_closedBall.mp
    refine cube ha.le fun μ => ?_
    have p := (le_div_iff₀ ha).mp (Int.floor_le (x μ / a))
    have r := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x μ / a))
    change |x μ + a * ((-⌊x μ / a⌋ : ℤ) : ℝ) - 0| ≤ a
    rw [Int.cast_neg, abs_le]
    constructor <;> nlinarith

theorem stays {ρ a : ℝ} {f : Test} {x c v : E4}
    (s : tsupport f ⊆ Metric.closedBall c ρ) (hx : x ∈ tsupport f)
    (h : dist (x + v) 0 ≤ 2 * a) :
    tsupport (shiftT v f) ⊆ Metric.closedBall 0 (2 * ρ + 2 * a) := by
  intro y hy
  have b := Metric.mem_closedBall.mp (s (shiftT_supp hy))
  have d : dist c x ≤ ρ := (dist_comm c x).le.trans (Metric.mem_closedBall.mp (s hx))
  have l : dist y (x + v) = dist (y - v) x := by
    rw [dist_eq_norm, dist_eq_norm, show y - (x + v) = y - v - x by abel]
  rw [Metric.mem_closedBall]
  exact (dist_triangle y (x + v) 0).trans (add_le_add (by rw [l]; linarith [dist_triangle (y - v) c x]) h)

end LatticeCentre

#print axioms LatticeCentre.cube
#print axioms LatticeCentre.pick
#print axioms LatticeCentre.stays
