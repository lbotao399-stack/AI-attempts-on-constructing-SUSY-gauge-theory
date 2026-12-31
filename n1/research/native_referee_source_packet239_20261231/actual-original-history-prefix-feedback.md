# Actual original paired history: prefix fit envelope, no spurious final-rate input

Companion to /agent_notes/lattice/PR2368-actual-bounded-deficit-fixed-cell-volume-RP-midpoint-EnergyNonneg-source-dec31.md §§9–12. Exact TwistedVacuum.Feedback/Agreement and PairedWords.LevelData from original single-grid packages mass_gap_u05_twisted_vacuum_20261230 and mass_gap_u05_paired_words_20261230 (refs/heads/dot-main). Source ScheduleReflection(5)–(8), blob beb174559c379ad9e4ffc9b8e89671e49aeee1ba.

Subtle native mismatch: LevelData requires links/columns errors ≤price_j * u(j+1,N), gas error at t ≤M*u(t,N), plus Feedback u. Final geometric error alone does not furnish Feedback; adjacent row need not be Lipschitz in e_{j+1} *alone*. Use actual e_l(N) = maximum normalized difference of physical/heat fitted trials in coordinates (6), zero on absent coordinates. Original (5)–(8) on common real unit ball gives e_l≤2 all l≤N and Feedback e away from N,N−1: local E,K,mass Lipschitz≤1/64 in adjacent sup coordinates, coupling coefficients d_s/r_l nonnegative and sum≤1/64, s+1≤l. Define U_j=max_{0≤l≤j}e_l. For j+1<N every l≤j has e_l≤U_{j+1}/64 since all adjacent and earlier arguments bounded by U_{j+1} and coefficient sum≤1/64. Thus U_j≤U_{j+1}/64 and U_j≤2 when j≤N, literal Feedback with zero lower-triangular coefficients. Now β and wave/column local differences at held j using adjacent levels ≤fixed actual physical price p_j U_{j+1}; β_{j+1} itself r_{j+1}U_{j+1}. Sum p_j for finitely many j<t independent N, original local constants and W_j bounded at fixed t. Actual compensated ket at t built from level-t arrays and coupling, same stationary terms and trial-independent clipping. Distinguished changed packing/regular entry and changed clipped gauge exponent as in ScheduleReflection §4 give Lipschitz ≤M_{d,t} e_t≤M_{d,t}U_t; no equality of scalar compensation required. Fixed s<t normalized marked start separate Products(6),(9),(10), does not use U_t. This supplies actual input error parameter for LevelData and Agreement.Feedback.rate, not assuming earlier rates. Fixed t eventually below exceptional UV top. Complete actual chronological arrays and actual local Cauchy row estimates remain named source: cannot infer row Lipschitz from arbitrary final history closeness.

Tiny native candidate, exact donor definition; no heavy replay:
```lean
import TwistedVacuum.Feedback
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
def actualPrefixError (e : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, N => e 0 N
  | j+1, N => max (actualPrefixError e j N) (e (j+1) N)
theorem actualPrefixError_le (e : ℕ → ℕ → ℝ) {j N : ℕ} {B : ℝ}
    (h : ∀ l ≤ j, e l N ≤ B) :
    actualPrefixError e j N ≤ B := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    exact max_le (ih (fun l hl => h l (by omega))) (h _ le_rfl)
theorem actualPrefixError_mem (e : ℕ → ℕ → ℝ)
    {l j N : ℕ} (h : l ≤ j) : e l N ≤ actualPrefixError e j N := by
  induction j with
  | zero =>
    have h' : l=0 := by omega
    subst l
    exact le_rfl
  | succ j ih =>
    by_cases h' : l ≤ j
    · exact (ih h').trans (le_max_left _ _)
    · have he : l=j+1 := by omega
      subst l
      exact le_max_right _ _
theorem actualPrefixError_feedback {e : ℕ → ℕ → ℝ}
    (h : Feedback e) (hunit : ∀ j N, j ≤ N → e j N ≤ 2) :
    Feedback (actualPrefixError e) := by
  refine ⟨fun j N => (h.1 0 N).trans (actualPrefixError_mem e (Nat.zero_le j)),
    (fun j N hj _ => actualPrefixError_le e (fun l hl => hunit l N (hl.trans hj))), ?_⟩
  intro j N hj
  let U := actualPrefixError e (j+1) N
  have hU : 0 ≤ U := (h.1 0 N).trans (actualPrefixError_mem e (Nat.zero_le (j+1)))
  have hlocal : actualPrefixError e j N ≤ U / 64 := by
    apply actualPrefixError_le
    intro l hl
    obtain ⟨d,hd,hs,hstep⟩ := h.2.2 l N (by omega)
    have hnext : e (l+1) N ≤ U := actualPrefixError_mem e (by omega)
    have hprev : e (l-1) N ≤ U := actualPrefixError_mem e (by omega)
    have hcur : e l N ≤ U := actualPrefixError_mem e (by omega)
    have hc : (∑ s ∈ Finset.range l, d s * e (s+1) N) ≤ U / 64 := by
      calc
        _ ≤ ∑ s ∈ Finset.range l, d s * U := by
          apply Finset.sum_le_sum
          intro s hs
          have hh := Finset.mem_range.mp hs
          exact mul_le_mul_of_nonneg_left
            (actualPrefixError_mem e (show s+1 ≤ j+1 by omega)) (hd s)
        _ = (∑ s ∈ Finset.range l, d s) * U := by rw [Finset.sum_mul]
        _ ≤ (1 / 64) * U := mul_le_mul_of_nonneg_right hs hU
        _ = U / 64 := by ring
    refine hstep.trans (max_le ?_ (max_le ?_ hc))
    · linarith
    · have hm : max (e (l-1) N) (e l N) ≤ U := max_le hprev hcur
      linarith
  refine ⟨fun _ => 0,fun _ => le_rfl,by simp,?_⟩
  exact hlocal.trans (le_max_left _ _)
end TwistedVacuum
end
```
Lean syntax unreplayed. Ordinary finite prefix maximum, not artificial guessed majorant; actual e Feedback and unit upper bound from original fitted common map. Root may use exact source with minimal Mathlib imports and literal donor Feedback extraction, no broad native claim.
