import NativeBound.Control

/-! Pay an arbitrary period-dependent constant by part of the exponent. The converse needs only the finite exceptional cutoffs. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

def Fine (tr : Trajectory) {ι : Type} (s : ℕ → ℕ → Prop)
    (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) (i : ℕ) : Prop :=
  ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, s i N → f z i N ≤ tr.a N ^ (w z - ε)

def Uniform (tr : Trajectory) {ι : Type} (s : ℕ → ℕ → Prop)
    (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) : Prop :=
  ∀ z, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i N, s i N → f z i N ≤ C * tr.a N ^ (w z - ε)

variable {tr : Trajectory} {ι : Type} {s : ℕ → ℕ → Prop}
  {w : ι → ℝ} {f : ι → ℕ → ℕ → ℝ} {i N : ℕ}

theorem pay (tr : Trajectory) (C b : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ N in atTop, C * tr.a N ^ (b - ε/2) ≤ tr.a N ^ (b - ε) := by
  have z := (tr.a_lim.rpow_const (p := ε/2) (Or.inr (half_pos h).le)).const_mul C
  rw [Real.zero_rpow (half_pos h).ne',mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with N a
  rw [show b - ε/2 = ε/2 + (b-ε) by ring,Real.rpow_add (tr.a_pos N),← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (tr.a_pos N).le _) (le_of_lt a)

theorem Fine.of_bound (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ᶠ N in atTop, s i N → f z i N ≤ C * tr.a N ^ (w z - ε)) :
    Fine tr s w f i := by
  intro z ε p
  obtain ⟨C,k⟩ := h z _ (half_pos p)
  filter_upwards [k,pay tr C (w z) p] with N a b
  exact fun u => (a u).trans b

theorem Fine.constant (a : Fine tr s w f i) (z : ι) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N, s i N → f z i N ≤ C * tr.a N ^ (w z - ε) := by
  obtain ⟨m,u⟩ := eventually_atTop.mp (a z ε e)
  obtain ⟨M,b⟩ := ((finite_Iio m).image (fun n => f z i n / tr.a n ^ (w z - ε))).bddAbove
  refine ⟨max 1 M,le_max_left _ _,fun N c => ?_⟩
  rcases lt_or_ge N m with l|l
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (tr.a_pos N) _)).mp
      ((b (mem_image_of_mem _ l)).trans (le_max_right _ _))
  · exact (u N l c).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (tr.a_pos _).le _) (le_max_left _ _))

end NativeDelay

#print axioms NativeDelay.pay
#print axioms NativeDelay.Fine.of_bound
#print axioms NativeDelay.Fine.constant
