import FirstPeriod.Prefix
import FirstPeriod.First

/-! Resample entire tuples. This auxiliary model agrees with the original at all late cutoffs of each fixed row. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def readRow {α : Type} (G : ℕ → ℕ → Prop) (K d : ℕ) (f : ℕ → ℕ → α) (i N : ℕ) : α :=
  f ((anchor G K i N).1*d) (anchor G K i N).2

def rows (M : Model) (G : ℕ → ℕ → Prop) : Model where
  R := M.R
  lo := M.lo
  hi := M.hi
  C₁ := M.C₁
  k := 1
  K := M.K
  V i := M.V (i*M.k)
  F := readRow G M.K M.k M.F
  FP := readRow G M.K M.k M.FP
  b := readRow G M.K M.k M.b
  q := readRow G M.K M.k M.q

variable {M : Model} {G : ℕ → ℕ → Prop}

theorem same (G : ℕ → ℕ → Prop)
    (h : ∀ i N, M.q (i+M.k) N = M.q i (N+M.K)) (i N : ℕ) :
    (rows M G).q (i+1) N = (rows M G).q i (N+M.K) := by
  change readRow G M.K M.k M.q (i+1) N = readRow G M.K M.k M.q i (N+M.K)
  unfold readRow
  rcases anchor_step G M.K i N with ⟨a,b⟩ | a
  · rw [a,b]
    simp only [Nat.succ_mul]
    exact h _ _
  · rw [a]

theorem shift (G : ℕ → ℕ → Prop) (pos : 0 < M.C₁)
    (h : ∀ i N, ∀ x ∈ Icc (M.lo+M.C₁) M.hi, ∃ y ∈ Icc (x-M.C₁) x,
      (M.b (i+M.k) N x).re = (M.b i (N+M.K) y).re)
    (i N : ℕ) (x : ℝ) (hx : x ∈ Icc (M.lo+M.C₁) M.hi) :
    ∃ y ∈ Icc (x-M.C₁) x, ((rows M G).b (i+1) N x).re = ((rows M G).b i (N+M.K) y).re := by
  simp only [rows, readRow]
  rcases anchor_step G M.K i N with ⟨a,b⟩ | a
  · rw [a,b]
    simp only [Nat.succ_mul]
    exact h _ _ _ hx
  · rw [a]
    exact ⟨x, ⟨sub_le_self _ pos.le, le_rfl⟩, rfl⟩

theorem original_at (good : ∀ i, ∀ᶠ N in atTop, G i N)
    {δ : ℝ} {i : ℕ} {c : ℕ → ℕ} (hc : StrictMono c) {H r e : ℝ}
    (a : (rows M G).At δ i c H r e) : M.At δ (i*M.k) c H r e := by
  have late := hc.tendsto_atTop.eventually (anchor_eventual good M.K i)
  refine ⟨a.pos, a.vacuum.congr' ?_, a.ratio.congr' ?_, a.energy.congr' ?_⟩
  · filter_upwards [late] with n hn
    simp only [rows, readRow, hn]
  · filter_upwards [late] with n hn
    simp only [Model.rat, rows, readRow, hn]
  · filter_upwards [late] with n hn
    simp only [Model.en, rows, readRow, hn]

end FirstPeriod

#print axioms FirstPeriod.same
#print axioms FirstPeriod.shift
#print axioms FirstPeriod.original_at
