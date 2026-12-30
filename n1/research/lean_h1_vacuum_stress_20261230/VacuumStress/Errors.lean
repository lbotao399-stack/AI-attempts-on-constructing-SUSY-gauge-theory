import VacuumStress.Visits

/-! Cofinal convergence of the prefix means to zero is stable under sublinear total errors. In particular a zero-density set of corrupted bounded readings is harmless. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000


def lowMean (w : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, |∑ l ∈ Finset.range n, w l| < n*ε

def tracks (w s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    |(∑ l ∈ Finset.range n, w l) - ∑ l ∈ Finset.range n, s l| ≤ n*ε

def sparse (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (((Finset.range n).filter (· ∈ E)).card:ℝ) ≤ n*ε

theorem tracks_self (w : ℕ → ℝ) : tracks w w := by
  intro ε hε
  exact Eventually.of_forall fun n => by rw [sub_self,abs_zero]; positivity

theorem tracks_symm {w s : ℕ → ℝ} (h : tracks w s) : tracks s w := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rwa [abs_sub_comm]

theorem tracks_sparse {w s : ℕ → ℝ} (hw : ∀ n, w n ∈ Icc (0:ℝ) 1)
    (hs : ∀ n, s n ∈ Icc (0:ℝ) 1) {E : Set ℕ} (hE : sparse E)
    (h : ∀ n, n ∉ E → w n = s n) : tracks w s := by
  intro ε hε
  filter_upwards [hE ε hε] with n hn
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.range n, if l ∈ E then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun l _ => ?_
      obtain ⟨hw₀,hw₁⟩ := hw l
      obtain ⟨hs₀,hs₁⟩ := hs l
      split
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rename_i he
        rw [h l he,sub_self,abs_zero]
    _ ≤ _ := by simpa only [Finset.sum_boole] using hn

theorem lowMean_transfer {w s : ℕ → ℝ} (h : tracks w s) (hw : lowMean w) : lowMean s := by
  intro ε hε N
  have h' := half_pos hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h _ h')
  obtain ⟨n,hn,hwn⟩ := hw _ h' (max N M)
  have hmn := hM n ((le_max_right _ _).trans hn)
  rw [abs_sub_comm] at hmn
  refine ⟨n,(le_max_left _ _).trans hn,?_⟩
  have htri := abs_add_le ((∑ l ∈ Finset.range n, s l) - ∑ l ∈ Finset.range n, w l)
    (∑ l ∈ Finset.range n, w l)
  rw [sub_add_cancel] at htri
  linarith

theorem lowMean_iff {w s : ℕ → ℝ} (h : tracks w s) : lowMean w ↔ lowMean s :=
  ⟨lowMean_transfer h,lowMean_transfer (tracks_symm h)⟩

#print axioms XuGap.VacuumStress.lowMean
#print axioms XuGap.VacuumStress.tracks
#print axioms XuGap.VacuumStress.sparse
#print axioms XuGap.VacuumStress.tracks_self
#print axioms XuGap.VacuumStress.tracks_symm
#print axioms XuGap.VacuumStress.tracks_sparse
#print axioms XuGap.VacuumStress.lowMean_transfer
#print axioms XuGap.VacuumStress.lowMean_iff

end XuGap.VacuumStress
