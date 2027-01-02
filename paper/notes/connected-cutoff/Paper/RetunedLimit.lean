import FlowAction
import Paper.LatticeCumulants

/-!
# Step 14. From a running hard cutoff to the fixed smooth law

The sharp endpoint includes the sixth-order adjustment of the port.
Both readings use the same doubled gauge lattice, the same positions and
the same two-link fermion transport. Each endpoint has its own coupling,
mixing matrix and vacuum denominator. The comparison price is taken after
the signed sum and integration for the prescribed test.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.ConnectedCutoff
open MeasureTheory Filter OrderedCumulants
open scoped Topology

variable {k : ℕ} {c : SU2 → ℝ}

/-- The unnormalized integrated difference for the whole ordered test. -/
def centered_test {N : ℕ+} (clip : YM.RG.Clip) (a β β' : ℝ) (c : SU2 → ℝ) (t : ℝ)
    (Z Z' : Matrix Field Field ℂ) (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : ℂ :=
  ∑ x : Fin k → Lattice N, (a : ℂ)^(4*k) * f (fun j => position a (x j)) *
    (∫ U, actionCentered β c t β' (flowAction clip) (column x l Z) (column x l Z') U ∂gaugeMeasure (N*2))

/-- Exact finite price. The target vacuum is nonzero at every depth. -/
theorem centered_test_iff {N : ℕ+} (clip : YM.RG.Clip) {t : ℝ} (hc : FiniteLaw c) (ht : 0 < t)
    (hs : t ≤ 1/2000) (a β β' : ℝ) (Z Z' : Matrix Field Field ℂ)
    (l : Fin k → Field) (f : (Fin k → Space) → ℂ) (ε : ℝ) :
    ‖latticeCorrelation (N := N) a β c Z l f -
      latticeCorrelation (N := N) a 0 (actionCutoff t β' (flowAction clip)) Z' l f‖ ≤ ε ↔
    ‖centered_test (N := N) clip a β β' c t Z Z' l f‖ ≤
      ε * ‖latticeIntegral (N := N) β c (fun _ => 1)‖ := by
  have hv' := (hc N β).1
  rw [compare_action_words hc (flowAction_smooth clip) ht hs]
  have he : (∑ x : Fin k → Lattice N, (a : ℂ)^(4*k) * f (fun j => position a (x j)) *
      ((∫ U, actionCentered β c t β' (flowAction clip) (column x l Z) (column x l Z') U ∂gaugeMeasure (N*2)) /
        latticeIntegral (N := N) β c (fun _ => 1))) =
      centered_test (N := N) clip a β β' c t Z Z' l f /
        latticeIntegral (N := N) β c (fun _ => 1) := by
    simp only [centered_test, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [he, norm_div, div_le_iff₀ (norm_pos_iff.mpr hv')]

variable (clip : ℕ → YM.RG.Clip) (N : ℕ → ℕ+) (a β β' t : ℕ → ℝ) (Z Z' : ℕ → Matrix Field Field ℂ)
    (l : Fin k → Field)

/-- A vanishing centered test price transfers any hard-limit value on the
same sequence. Only eventual control of this one joint test is used. -/
theorem smooth_of_hard (hc : FiniteLaw c)
    (ht : ∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1/2000)
    (f : (Fin k → Space) → ℂ) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop,
      ‖centered_test (N := N n) (clip n) (a n) (β n) (β' n) c (t n) (Z n) (Z' n) l f‖ ≤
        ε n * ‖latticeIntegral (N := N n) (β n) c (fun _ => 1)‖)
    {z : ℂ} (hz : Tendsto (fun n => latticeCorrelation (N := N n) (a n)
      0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l f) atTop (𝓝 z)) :
    Tendsto (fun n => latticeCorrelation (N := N n) (a n) (β n) c (Z n) l f) atTop (𝓝 z) := by
  have hdiff : Tendsto (fun n => latticeCorrelation (N := N n) (a n) (β n) c (Z n) l f -
      latticeCorrelation (N := N n) (a n) 0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l f) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [ht,hd] with n hn hv
    exact (centered_test_iff (clip n) hc hn.1 hn.2 _ _ _ _ _ _ _ _).mpr hv
  simpa only [sub_add_cancel, zero_add] using hdiff.add hz

/-- Retained connected data for the running hard law suffice for a common
product limit, subject to the integrated comparison for the full test.
The hard mask varies with the depth, so we apply the same `all_moments`
argument as `lattice_limit` directly to that array. No centered error
quotas on the proper subwords of the smooth reading are required. -/
theorem retuned_limit (hc : FiniteLaw c)
    (ht : ∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1/2000) (u : Fin k → Space → ℂ)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop,
      ‖centered_test (N := N n) (clip n) (a n) (β n) (β' n) c (t n) (Z n) (Z' n) l
        (fun x => ∏ i, u i (x i))‖ ≤ ε n * ‖latticeIntegral (N := N n) (β n) c (fun _ => 1)‖)
    (b : ℕ → ℝ) (hb : ∀ s, 0 < b s) (hm : Antitone b)
    (hs : Summable fun s => b s ^ 17) (h0 : Tendsto b atTop (𝓝 0))
    (h : ∀ I : Finset (Fin k), I.Nonempty →
      ∃ (C : ℝ) (B : ℕ → ℕ → ℂ), 0 ≤ C ∧ (∀ r, CauchySeq (B r)) ∧
        ∀ r, ∀ᶠ n in atTop, ∃ (D : Finset ℕ) (R : ℕ → ℂ),
          connected (fun i => (l i).fermionic)
            (moment (N := N n) (a n) 0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l u) I -
              B r n = ∑ s ∈ D, R s ∧
          ∀ s ∈ D, ‖R s‖ ≤ C * b s ^ 18 * (if s ≤ r then b r / b s else 1)) :
    ∃ z : ℂ,
      Tendsto (fun n => latticeCorrelation (N := N n) (a n) 0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l
        (fun x => ∏ i, u i (x i))) atTop (𝓝 z) ∧
      Tendsto (fun n => latticeCorrelation (N := N n) (a n) (β n) c (Z n) l
        (fun x => ∏ i, u i (x i))) atTop (𝓝 z) := by
  have hh : ∃ z : ℂ, Tendsto (fun n => latticeCorrelation (N := N n) (a n)
      0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l (fun x => ∏ i, u i (x i))) atTop (𝓝 z) := by
    by_cases hk : 0 < k
    · obtain ⟨L,hL⟩ := all_moments (fun i => (l i).fermionic)
        (fun n => moment (N := N n) (a n) 0 (actionCutoff (t n) (β' n) (flowAction (clip n))) (Z' n) l u) b hb hm hs h0 h
      refine ⟨L Finset.univ, ?_⟩
      simpa only [moment, subword_univ] using (hL Finset.univ ⟨⟨0,hk⟩, Finset.mem_univ _⟩)
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      subst k
      refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [ht] with n hn
      have hv := (action_finite (N := N n) (b := β' n) (flowAction_smooth (clip n)) hn.1 hn.2 (tame_const 1)).2
      simp [latticeCorrelation, expectation, div_self hv]
  obtain ⟨z,hz⟩ := hh
  exact ⟨z,hz,smooth_of_hard clip N a β β' t Z Z' l hc ht _ he hd hz⟩

end Paper.ConnectedCutoff
