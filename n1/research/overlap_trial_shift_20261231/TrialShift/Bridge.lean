import TrialShift.Lane

/-! On a missing edge pull both endpoint readings from the same predecessor, at the same microscopic cutoff. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

variable {a b d : ℕ} {A : ℝ}

def completed (S : Disk F) (d K : ℕ) (C : ℝ) (a b : ℕ) (A : ℝ) : Model :=
  rows (lane S d K C a b) (usable S d K C a b A)

theorem live_shift (hc : 0 < C) (base : ∀ N, usable S d K C a b A 0 N)
    (i N : ℕ) (x : ℝ) (hx : x ∈ Icc (F.lo+C) F.hi) :
    ∃ y ∈ Icc (x-C) x, ((completed S d K C a b A).b (i+1) N x).re =
      ((completed S d K C a b A).b i (N+K) y).re := by
  let G := usable S d K C a b A
  change ∃ y ∈ Icc (x-C) x, (readRow G K 1 (lane S d K C a b).b (i+1) N x).re =
    (readRow G K 1 (lane S d K C a b).b i (N+K) y).re
  unfold readRow
  rcases anchor_step G K i N with ⟨u,v⟩ | u
  · have m := (anchor_valid base K (i+1) N).2
    change G (anchor G K (i+1) N).1 (anchor G K (i+1) N).2 at m
    rw [u] at m
    obtain ⟨y,hy,s⟩ := m.2 i rfl x hx
    have hx' : x ∈ F.I := ⟨by linarith [hx.1], hx.2⟩
    have hy' : y ∈ F.I := ⟨by linarith [hx.1, hy.1], hy.2.trans hx.2⟩
    refine ⟨y,hy,?_⟩
    rw [u,v]
    simp only [Nat.mul_one, lane, S.b_eq _ _ x hx', S.b_eq _ _ y hy', Complex.ofReal_re]
    rw [← Nat.add_assoc a, ← Nat.add_assoc b]
    exact s
  · rw [u]
    exact ⟨x,⟨sub_le_self _ hc.le,le_rfl⟩,rfl⟩

theorem late_at (ok : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    {i : ℕ} {c : ℕ → ℕ} (hc : StrictMono c)
    {x H r e : ℝ} (hx : x ∈ Ioo F.lo F.hi)
    (t : (completed S d K C a b A).At x i c H r e) :
    LimitsAt S x ((a+i)*d) (fun n => b+c n) H r e := by
  have m := original_at (M := lane S d K C a b) ok hc t
  change (lane S d K C a b).At x (i*1) c H r e at m
  rw [Nat.mul_one] at m
  exact lane_at hx m

end TrialShift

#print axioms TrialShift.live_shift
#print axioms TrialShift.late_at
