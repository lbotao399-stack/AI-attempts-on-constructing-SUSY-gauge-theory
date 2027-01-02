import Su2Exchange.RowMass

/-! A finite-range map enlarges the support once. Long factors obey the bound on every input. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

variable {p : I → Site (n*3)} {J : ℕ} {D : ℝ}

variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

def LocalMap (p : I → Site (n*3)) (J : ℕ)
    (P : (I → Y) → Remaining n → SU2) : Prop :=
  ∀ l w v, (∀ i, Network.length l.val.val.1 (p i) ≤ J → w i = v i) → P w l = P v l

def SmallImage (p : I → Site (n*3)) (J : ℕ) (P : (I → Y) → Remaining n → SU2)
    (u : Y → ℝ) (R δ : ℝ) (z : Remaining n → SU2) : Prop :=
  ∀ l w, (∀ i, Network.length l.val.val.1 (p i) ≤ J → |u (w i)| ≤ R) →
    ‖adMatrix (P w l) - adMatrix (z l)‖ ≤ δ

omit [DecidableEq I] in
theorem through_shell (e : Index n) (J : ℕ) {l : Remaining n}
    (h : gap e.1 l ≤ e.2.val) {i : I} (hi : Network.length l.val.val.1 (p i) ≤ J) :
    i ∈ expandedShell p J e :=
  mem_filter.mpr ⟨mem_univ _,(Network.triangle _ l.val.val.1 _).trans (Nat.add_le_add h hi)⟩

omit [DecidableEq I] in
theorem transformed_support (h : LocalMap p J P) (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z : Remaining n → SU2) : Supported (expandedShell p J) (fun e w => factor f z e (P w)) := by
  intro e w v h'
  apply independent_of_exterior f z
  intro l hl
  exact h l w v fun i hi => h' i (through_shell e J (mem_filter.mp hl).2 hi)

def longShells (n N : ℕ) := univ.filter fun e : Index n => N ≤ e.2.val

def smallCoeff (s δ : ℝ) (N : ℕ) :=
  shellCost s * (δ + 2 * Real.exp (-(s/2) * N))

theorem smallCoeff_nonneg (hs : 0 < s) (hδ : 0 ≤ δ) (N : ℕ) :
    0 ≤ smallCoeff s δ N :=
  mul_nonneg (shellCost_pos s hs).le (by positivity)

omit [DecidableEq I] [NeZero n] in
theorem scale_split (hs : 0 < s) (hδ : 0 ≤ δ) (N : ℕ) (e : Index n)
    {b : ℝ} (hl : |b| ≤ shellCost s * 2 * Real.exp (-(2*s) * e.2.val))
    (hr : |b| ≤ shellCost s * δ * Real.exp (-(2*s) * e.2.val) ∨ e ∈ longShells n N) :
    |b| ≤ uniformFactors n s (smallCoeff s δ N) e := by
  have h₀ := (shellCost_pos s hs).le
  unfold uniformFactors smallCoeff
  rcases hr with h|h
  · apply h.trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) h₀)
      _ (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) e.2.val])
  apply hl.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) h₀) (Real.exp_pos _).le)
  rw [← mul_assoc (shellCost s) 2, mul_assoc (shellCost s * 2),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk : (N:ℝ) ≤ e.2.val := by exact_mod_cast (mem_filter.mp h).2
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hk hs.le])

end XuGap.Su2Construction.Exchange
end
