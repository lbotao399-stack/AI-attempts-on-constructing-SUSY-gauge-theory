import SectorGap.FitBound
import SectorGap.FitGrid

/-!
# A scalar, d+1 row test with the same short-distance exponent

The constants in Rows are existential. Enlarging both by a factor
depending on the output dimension only is therefore harmless. Neither
the start indices nor the scales change in this comparison.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi Handoff

variable {L : Type} {d : ℝ} {k : ℕ} {f : stage → Words L} {F : Words L}
  {r rate : ℕ → ℝ} {p : Profiles} {v w : L} {x : Fin k → L}

def ScalarRows (d : ℝ) (f : stage → Words L) (r rate : ℕ → ℝ)
    (p : Profiles) (v w : L) (x : Fin k → L) : Prop :=
  ∃ (R : ℕ → ℝ) (C : Scene L d → ℝ) (start : Scene L d → ℕ),
    (∀ j, 0 < R j) ∧ (∀ s, 0 < C s) ∧ ∀ j, Screen (R j)
      (fun u : Live p r start j => C u.s * rate j)
      (fun a u => data (f a) v w x u.s u.h₁ u.h₂ u.e)

theorem scalar_iff (lim : Limits d f F) (hp : ∀ j, 0 < rate j) :
    ScalarRows d f r rate p v w x ↔ Rows d f r rate p v w x := by
  have cv (start : Scene L d → ℕ) (j : ℕ) :
      Tendsto (fun a (u : Live p r start j) => data (f a) v w x u.s u.h₁ u.h₂ u.e)
        tails (𝓝 (fun u => data F v w x u.s u.h₁ u.h₂ u.e)) :=
    tendsto_pi_nhds.mpr fun u => lim.data_tendsto v w x u.s u.h₁ u.h₂ u.e u.safe
  constructor
  · rintro ⟨R,C,start,hr,hc,h⟩
    refine ⟨fun j => ((k : ℝ) + 1) * R j,fun s => ((k : ℝ) + 1) * C s,start,
      fun j => mul_nonneg (by positivity) (hr j).le,fun j => ?_⟩
    simp only [mul_assoc]
    exact (h j).tests (hr j) (fun u => mul_pos (hc u.s) (hp j)) (cv start j)
  · rintro ⟨R,C,start,hr,h⟩
    have pos (j) : 0 < R j + 1 := add_pos_of_nonneg_of_pos (hr j) zero_lt_one
    have pos' (s) : 0 < |C s| + 1 := by positivity
    refine ⟨fun j => R j + 1,fun s => |C s| + 1,start,pos,pos',fun j => ?_⟩
    obtain ⟨c,mem,good⟩ :=
      (fixed_scale lim p r rate v w x C start j (hr j)).mp (h j)
    refine screen_of_fit (cv start j) (pos j) (fun u => mul_pos (pos' u.s) (hp j))
      (c := c) (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) mem)
      (fun i => (good i).trans (mul_le_mul_of_nonneg_right ?_ (hp j).le))
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

#print axioms SectorGap.Fit.scalar_iff
end SectorGap.Fit
