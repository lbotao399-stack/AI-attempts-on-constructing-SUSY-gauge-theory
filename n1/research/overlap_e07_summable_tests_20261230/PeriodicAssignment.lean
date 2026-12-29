import WindowSeries

/-!
# The periodic assignment estimate on the space of actual jets

The input maps are only required on the linear span of realized
derivative arrays. We do not extend a vector-valued map to arbitrary
arrays. The subspace need not be complete.
-/
noncomputable section
open UnitAddTorus Finset Filter Topology
namespace E07.Review

variable {p h : ℕ}

/-- Sup over all ordered partials of order at most h, then over the torus. -/
def testSpace (p h : ℕ) : Submodule ℂ (Window p h) :=
  Submodule.span ℂ {f | ∃ J, IsJet h J ∧ f = window h J}

def test (h : ℕ) (J : Jet p) (hd : IsJet (h + (p+1)) J) : testSpace p h :=
  ⟨window h J, Submodule.subset_span ⟨J, fun a ha =>
    hd a (ha.trans_le (Nat.le_add_right _ _)), rfl⟩⟩

def testMode (h : ℕ) (v : Fin p → ℤ) : testSpace p h :=
  test h (modeJet v) (mode_isJet _ v)

theorem test_series {J : Jet p} {C : ℝ} (hC : 0 ≤ C) (hd : IsJet (h + (p+1)) J)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) :
    HasSum (fun v => mFourierCoeff (J []) v • testMode h v) (test h J hd) := by
  unfold HasSum
  rw [tendsto_subtype_rng]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact window_series hC hd bound

theorem test_mode_bound (h : ℕ) (v : Fin p → ℤ) :
    ‖testMode h v‖ ≤ (2 * Real.pi)^h * ((freq v : ℝ) + 1)^h :=
  window_growth h v

variable {A U V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 75000 in
/-- No expansion, coefficient bound or absolute convergence premise. -/
theorem periodic_assignment (s : Finset A) (T : A → testSpace p h →ₗ[ℂ] V)
    (J : U → Jet p) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ u, IsJet (h + (p+1)) (J u))
    (bound : ∀ u a, a.length ≤ h + (p+1) → ‖J u a‖ ≤ C)
    (common : ∀ x, ∑ i ∈ s, ‖T i x‖ ≤ b * ‖x‖) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖T i (test h (J u) (hd u))‖)) ≤
      b * (C * (2 * Real.pi)^h * (2 * 4^p)) := by
  exact smooth_assignment (𝕜 := ℂ) (A := A) (V := V) (X := ↥(testSpace p h))
    (U := U) (p := p) (K := (2 * Real.pi)^h) (C := C) s T (testMode h) (fun u => test h (J u) (hd u))
    (fun u => mFourierCoeff (J u []))
    h hC (by positivity) hb common (fun u => test_series hC (hd u) (bound u))
    (fun u => jet_envelope (hd u) (bound u)) (test_mode_bound h)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 75000 in
theorem periodic_assignment_limit {N : Type*} (l : Filter N) (s : N → Finset A)
    (T : N → A → testSpace p h →ₗ[ℂ] V)
    (J : U → Jet p) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ u, IsJet (h + (p+1)) (J u))
    (bound : ∀ u a, a.length ≤ h + (p+1) → ‖J u a‖ ≤ C)
    (b : N → ℝ) (common : ∀ n x, ∑ i ∈ s n, ‖T n i x‖ ≤ b n * ‖x‖)
    (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, sSup (Set.range
      (fun u => ‖T n i (test h (J u) (hd u))‖))) l (𝓝 0) := by
  have limit : Tendsto (fun n => |b n| * (C * (2 * Real.pi)^h * (2 * 4^p))) l (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using hb.abs.mul_const (C * (2 * Real.pi)^h * (2 * 4^p))
  refine squeeze_zero (fun n => sum_nonneg fun i _ => ?_) (fun n => ?_) limit
  · apply Real.sSup_nonneg
    rintro _ ⟨u,rfl⟩
    exact norm_nonneg _
  · refine periodic_assignment (s n) (T n) J hC (abs_nonneg _) hd bound (fun x => ?_)
    exact (common n x).trans (mul_le_mul_of_nonneg_right (le_abs_self (b n)) (norm_nonneg x))

#print axioms E07.Review.testSpace
#print axioms E07.Review.test
#print axioms E07.Review.testMode
#print axioms E07.Review.test_series
#print axioms E07.Review.test_mode_bound
#print axioms E07.Review.periodic_assignment
#print axioms E07.Review.periodic_assignment_limit
end E07.Review
