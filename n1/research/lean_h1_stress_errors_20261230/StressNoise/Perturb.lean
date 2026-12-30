import StressNoise.Estimate
import VacuumStress.Errors

/-! A single condition on the three reported numbers. Rates and exceptional sets need not be known to the observer. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def reliable (u : ℕ → Triple) (q : ℕ → Curve) : Prop :=
  ∀ δ : ℝ, 0 < δ → sparse {n | ¬ accurate (u n) (q n) δ}

def clippedError (u : Triple) (q : Curve) : ℝ :=
  min 1 (max |u.first - quad q 1| (max |u.second - quad q 2| |u.third - quad q 3|))

theorem clipped_nonneg (u : Triple) (q : Curve) : 0 ≤ clippedError u q :=
  le_min zero_le_one ((abs_nonneg _).trans (le_max_left _ _))

theorem accurate_iff (u : Triple) (q : Curve) {δ : ℝ} (hd : δ < 1) :
    clippedError u q ≤ δ ↔ accurate u q δ := by
  simp only [clippedError,min_le_iff,not_le.mpr hd,false_or,max_le_iff,accurate]

theorem density_tracks {w s : ℕ → ℝ} (hw : ∀ n, w n ∈ Icc (0:ℝ) 1)
    (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    (h : ∀ δ : ℝ, 0 < δ → sparse {n | δ < |w n - s n|}) : tracks w s := by
  intro ε hε
  let E := {n | ε / 2 < |w n - s n|}
  filter_upwards [h _ (half_pos hε) _ (half_pos hε)] with n hn
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.range n, ((if l ∈ E then (1:ℝ) else 0) + ε/2) := by
      refine Finset.sum_le_sum fun l _ => ?_
      obtain ⟨hw₀,hw₁⟩ := hw l
      obtain ⟨hs₀,hs₁⟩ := hs l
      split
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rename_i he
        rw [zero_add]
        exact le_of_not_gt he
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_boole]
      change (((Finset.range n).filter (· ∈ E)).card:ℝ) ≤ n*(ε/2) at hn
      linarith

theorem sparse_down {D E : Set ℕ} (hE : sparse E) (h : D ⊆ E) : sparse D := by
  intro ε hε
  filter_upwards [hE ε hε] with n hn
  refine le_trans ?_ hn
  exact_mod_cast Finset.card_le_card (show (Finset.range n).filter (· ∈ D) ⊆ (Finset.range n).filter (· ∈ E) from fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,h (Finset.mem_filter.mp hx).2⟩)

theorem score_tracks {u : ℕ → Triple} {q : ℕ → Curve} (h : reliable u q)
    {k : ℝ} (hk : 0 ≤ k) :
    tracks (fun n => score k (u n)) (fun n => target k (q n)) := by
  refine density_tracks (fun _ => clamp_mem _) (fun _ => clamp_mem _) ?_
  intro δ hδ
  refine sparse_down (h δ hδ) ?_
  exact fun _ he ha => (not_lt.mpr (score_close ha hk)) he

#print axioms XuGap.StressNoise.reliable
#print axioms XuGap.StressNoise.clippedError
#print axioms XuGap.StressNoise.clipped_nonneg
#print axioms XuGap.StressNoise.accurate_iff
#print axioms XuGap.StressNoise.density_tracks
#print axioms XuGap.StressNoise.sparse_down
#print axioms XuGap.StressNoise.score_tracks

end XuGap.StressNoise
