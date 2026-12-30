import XuGap.EnergyBlocks
import XuGap.TimeShell
import XuGap.TimeWaves

/-!
# Killing a high transfer at the appropriate end of a word

At the left end all input bands are allowed. At the right end all
output bands are allowed. The energy spectrum is nonnegative.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

variable {m n : ℕ} {C K : ℝ} (A : TimeField E m C)

def TimeField.Spectral : Prop :=
  ∃ a : ∀ j, IntervalGroup H j, ∀ j k t,
    A.block j k t = (a j).actual t * A.block j k 0 * (a k).actual (-t)

variable [CompleteSpace H] {A}

theorem TimeField.spectral_zero (hs : A.Spectral) (f : TimeTest) (j k : ℕ)
    (hg : ∀ x ∈ Set.Icc (j:ℝ) (j+1), ∀ y ∈ Set.Icc (k:ℝ) (k+1), timeFreq f (x-y) = 0) :
    (∫ t, f t • A.block j k t) = 0 := by
  obtain ⟨a,ha⟩ := hs
  calc
    _ = ∫ t, f t • ((a j).actual t * A.block j k 0 * (a k).actual (-t)) :=
      integral_congr_ae (Eventually.of_forall (fun t => congrArg (fun B => f t • B) (ha j k t)))
    _ = _ := (a j).integral_zero (a k) _ _ hg

theorem TimeField.rising_left (hs : A.Spectral) (hk : 0 < K) (hn : (n:ℝ) ≤ K)
    (u : D) : E.read n (A.smear (timeDilate timeRising K) u) = 0 := by
  rw [EnergyPieces.read, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hj : j+1 ≤ n)
  refine tendsto_nhds_unique (A.resolve _ u j) ?_
  have h (k : ℕ) : (∫ t, timeDilate timeRising K t • A.block j k t) = 0 := by
    apply TimeField.spectral_zero hs
    intro x hx y hy
    exact timeRising_zero hk (by linarith [hx.2, hy.1, Nat.cast_nonneg (α := ℝ) k])
  simp only [h, zero_apply,Finset.sum_const_zero]
  exact tendsto_const_nhds

theorem TimeField.falling_right (hs : A.Spectral) (hk : 0 < K) (hn : (n:ℝ) ≤ K)
    (a : EnergyInput E n) (v : H) :
    A.smear (timeDilate timeFalling K) (a.includeBand v) = 0 := by
  apply E.sep
  intro j
  refine tendsto_nhds_unique (A.resolve _ _ j) ?_
  have h (k : ℕ) :
      (∫ t, timeDilate timeFalling K t • A.block j k t) (E.piece k (a.includeBand v)) = 0 := by
    rcases lt_or_ge k n with hk' | hk'
    · have hu : (k:ℝ)+1 ≤ n := by exact_mod_cast (hk' : k+1 ≤ n)
      rw [TimeField.spectral_zero hs _ _ _ (fun x hx y hy =>
        timeFalling_zero hk (by linarith [hy.2,hx.1,Nat.cast_nonneg (α := ℝ) j]))]
      rfl
    · rw [a.outside k hk', map_zero]
  simp only [h, Finset.sum_const_zero]
  exact tendsto_const_nhds

end XuGap
