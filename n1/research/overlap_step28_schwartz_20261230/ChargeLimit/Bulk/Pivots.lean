import ChargeLimit.Bulk.Height

/-! Every nonroot vertex contributes its three nontree outgoing edges. Process wraps before interiors on the same leading axis. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def pivots (N : ℕ+) := (Finset.univ : Finset (Edge N)).filter
  (fun e => e.1 ≠ corner N ∧ e.2 ≠ dir e.1)

lemma pivot {e : Edge N} : e ∈ pivots N ↔ e.1 ≠ corner N ∧ e.2 ≠ dir e.1 := by
  simp [pivots]

lemma axes (i : Fin 4) : (∑ j : Fin 4, if j ≠ i then 1 else (0:ℕ)) = 3 := by
  revert i
  decide

lemma number (N : ℕ+) : (pivots N).card = 3 * (vertices N).card := by
  rw [pivots,Finset.card_filter,Fintype.sum_prod_type]
  have hh (x : Lattice N) :
      (∑ j : Fin 4, if x ≠ corner N ∧ j ≠ dir x then 1 else (0:ℕ)) =
        if x ≠ corner N then 3 else 0 := by
    by_cases he : x = corner N
    · simp [he]
    simp only [he,ne_eq,not_false_eq_true,true_and,if_true]
    exact axes _
  simp only [hh]
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  congr 2
  ext x
  simp [vertices]

def phase (i j : Fin 4) : ℕ := if j < i then 2*j.val else 2*i.val + 1

def rank (e : Edge N) : ℕ ×ₗ ℕ :=
  toLex (phase (dir e.1) e.2,height e.1)

lemma phase_mono (h : i ≤ k) (hj : j ≠ i) (hk : j ≠ k) : phase i j ≤ phase k j := by
  unfold phase
  split_ifs <;> omega

end ChargeLimit.Bulk
