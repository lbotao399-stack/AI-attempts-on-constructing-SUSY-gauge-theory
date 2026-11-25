-- SPDX-License-Identifier: Apache-2.0
import OctoberGradeTransport
import YM.SharpGram.Prices.FirstFloor

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.Lattice YM.RG YM.Bid YM.Extra.Histories YM.SharpGram
open scoped BigOperators

/-- At degree four there is no contribution from the scalar column,
    even when the input has a nonzero scalar component. -/
theorem grade_four_coordinate {G : Gauge} (hG : G.Simple) {d : ℕ} {F : Labels.Frame G d}
    {T : Heading F} {f c : ℝ} (h : ThresholdDiagonal F T f c) (L : Side)
    (x : F.Coeff) (j : F.Index) (hj : (F.grades j).1 = 4) :
    T.leads L x j = (L.val : ℂ) ^ (d-4) *
      ((c/f : ℝ) : ℂ) ^ (F.grades j).2 * x j := by
  have nonunit : j ≠ 0 := by
    rintro rfl
    simp [F.zero_degree] at hj
  have commute : F.core (T.leads L x) = T.leads L (F.core x) := by
    change F.core (T.map (vowel F L x)) = T.map _
    rw [← T.core_comm, Work.G08.core_vowel]
    rfl
  have read := leading_coordinate h L (F.core x) j (fun i hi => by
    by_cases hz : i = 0
    · simp [hz, Labels.Frame.core]
    · have := toFirst F hG i hz
      omega)
  rw [← commute] at read
  simpa [Labels.Frame.core, Function.update_of_ne nonunit, hj] using read

/-- Sum the exact degree-four step errors of the actual factory at its
    original finite mesh and period. The statement also applies to n = 0. -/
theorem grade_four_interval {G : Gauge} (hG : G.Simple) {C : Family G} {W : Worth}
    (paid : TrueSteps C W) (d m n N p : ℕ) (hr : C.ref d ≤ m) (hm : m+n ≤ N)
    (x : (C.labels.level d).Coeff) (j : (C.labels.level d).Index)
    (hj : ((C.labels.level d).grades j).1 = 4) :
    let F := C.labels.level d
    let z := fun k => ((C.factory d N p).entries k x).x
    let w := fun k => C.S.a k ^ (d-4) * (C.path.levels.budget k).threshold ^ (F.grades j).2
    ‖z m j / (w m : ℂ) - z (m+n) j / (w (m+n) : ℂ)‖ ≤
      ∑ k ∈ Finset.range n, barunit (C.S.block (m+k)) * F.coeffSize (F.core (z (m+k+1))) / w (m+k) := by
  classical
  dsimp only
  let F := C.labels.level d
  let z (k : ℕ) := ((C.factory d N p).entries k x).x
  let w (k : ℕ) := C.S.a k ^ (d-4) * (C.path.levels.budget k).threshold ^ (F.grades j).2
  let v (k : ℕ) := z (m+k) j / (w (m+k) : ℂ)
  have pos (k : ℕ) : 0 < w k :=
    mul_pos (pow_pos (C.S.a_pos _) _) (pow_pos (C.path.levels.budget k).threshold_pos _)
  have diff (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖v k - v (k+1)‖ ≤ barunit (C.S.block (m+k)) * F.coeffSize (F.core (z (m+k+1))) / w (m+k) := by
    let s := m+k
    have hk' := Finset.mem_range.mp hk
    obtain ⟨T,diag,_,error⟩ := (paid.reads d s N p (by dsimp [s]; omega) (by dsimp [s]; omega)).reaches
    have estimate : ‖z s j - T.leads (C.S.block s) (z (s+1)) j‖ ≤
        barunit (C.S.block s) * F.coeffSize (F.core (z (s+1))) := by
      apply le_trans _ (error x)
      exact Finset.single_le_sum (fun i _ =>
        norm_nonneg ((z s - T.leads (C.S.block s) (z (s+1))) i)) (Finset.mem_univ j)
    rw [grade_four_coordinate hG diag _ _ j hj] at estimate
    have ratio : ((C.S.block s).val : ℝ) ^ (d-4) *
        ((C.path.levels.budget s).threshold / (C.path.levels.budget (s+1)).threshold) ^
          (F.grades j).2 = w s / w (s+1) := by
      dsimp [w]
      rw [C.S.a_step s, div_pow, div_pow]
      have hL : ((C.S.block s).val : ℝ) ≠ 0 := by positivity
      field_simp [hL, (C.S.a_pos s).ne', (C.path.levels.budget (s+1)).threshold_pos.ne']
    have ratioC := congrArg Complex.ofReal ratio
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_div] at ratioC
    rw [Complex.ofReal_div, ratioC] at estimate
    change ‖z s j / (w s : ℂ) - z (s+1) j / (w (s+1) : ℂ)‖ ≤ _
    have factor : z s j / (w s : ℂ) - z (s+1) j / (w (s+1) : ℂ) =
        (z s j - ((w s : ℂ) / (w (s+1) : ℂ)) * z (s+1) j) / (w s : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr (pos s).ne',
        Complex.ofReal_ne_zero.mpr (pos (s+1)).ne']
    rw [factor, norm_div, Complex.norm_real, Real.norm_of_nonneg (pos s).le]
    exact div_le_div_of_nonneg_right estimate (pos s).le
  have tel := Finset.sum_range_sub' v n
  change ‖v 0 - v n‖ ≤ _
  rw [← tel]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum diff)

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.grade_four_coordinate
#print axioms OctoberRecovery.Sharp.grade_four_interval
