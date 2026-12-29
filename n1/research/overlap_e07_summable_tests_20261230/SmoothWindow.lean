import PeriodicAssignment

/-!
# Smooth periodic tests with only a finite derivative norm

The maps on smooth tests need not be defined on all C^h tests. We
pass to the span of the smooth arrays inside the finite window.
-/
noncomputable section
open UnitAddTorus Finset Filter Topology
namespace E07.Review
variable {p h : ℕ}

def SmoothJet (J : Jet p) : Prop := ∀ m, IsJet m J

def smoothSpace (p h : ℕ) : Submodule ℂ (Window p h) :=
  Submodule.span ℂ {f | ∃ J, SmoothJet J ∧ f = window h J}

def smoothTest (h : ℕ) (J : Jet p) (d : SmoothJet J) : smoothSpace p h :=
  ⟨window h J, Submodule.subset_span ⟨J,d,rfl⟩⟩

def smoothMode (h : ℕ) (v : Fin p → ℤ) : smoothSpace p h :=
  smoothTest h (modeJet v) (fun m => mode_isJet m v)

theorem window_le {J : Jet p} {C : ℝ} (hc : 0 ≤ C)
    (b : ∀ a, a.length ≤ h → ‖J a‖ ≤ C) :
    ‖window h J‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun a => b (List.ofFn a.2) ?_
  simpa using Nat.le_of_lt_succ a.1.isLt

theorem get_window_le (J : Jet p) (a : List (Fin p)) (ha : a.length ≤ h) :
    ‖J a‖ ≤ ‖window h J‖ := by
  let i : Slots p h := ⟨⟨a.length, Nat.lt_succ_of_le ha⟩, a.get⟩
  have eq : window h J i = J a := by simp [window, i]
  rw [← eq]
  exact norm_le_pi_norm (window h J) i

theorem smooth_series {J : Jet p} (hd : SmoothJet J) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) :
    HasSum (fun v => mFourierCoeff (J []) v • smoothMode h v) (smoothTest h J hd) := by
  unfold HasSum
  rw [tendsto_subtype_rng]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact window_series hC (hd _) bound

#print axioms E07.Review.SmoothJet
#print axioms E07.Review.smoothSpace
#print axioms E07.Review.smoothTest
#print axioms E07.Review.smoothMode
#print axioms E07.Review.window_le
#print axioms E07.Review.get_window_le
#print axioms E07.Review.smooth_series
end E07.Review
