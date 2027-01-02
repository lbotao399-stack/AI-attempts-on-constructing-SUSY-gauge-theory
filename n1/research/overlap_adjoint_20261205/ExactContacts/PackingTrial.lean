import ExactContacts.PackingAverage
import ExactContacts.PackedTest

/-!
# Multiplicative tests with completely different coefficients at different sites
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {s : Finset (Link n)} {T : Finset (Site n)} {C : ℝ}

def patchSum (G : Site n → Config n → ℝ) (T : Finset (Site n)) (U : Config n) :=
  ∑ x ∈ T, G x ((shift x).cfg U)

theorem patch_cont {G : Site n → Config n → ℝ} (g : ∀ x, Continuous (G x))
    (T : Finset (Site n)) : Continuous (patchSum G T) := by
  exact continuous_finset_sum T fun x _ => (g x).comp (show Continuous (shift x).cfg from
    continuous_pi fun _ => continuous_apply _)

theorem patch_avg [NeZero J] {G : Site n → Config n → ℝ} (w : Apart s T)
    (g : ∀ x U V, (∀ l ∈ s, U l = V l) → G x U = G x V)
    (a : ∀ x U, avg (fun i : Choices n J => Real.exp (G x (randomize R U U s i))) ≤ C)
    (c : 1 ≤ C) (U : Config n) :
    avg (fun z : T → Choices n J =>
      Real.exp (patchSum G T (multiplier s R z * U))) ≤ C^(n^4) := by
  let f := fun (x : T) (i : Choices n J) =>
    Real.exp (G x.val (randomize R ((shift x.val).cfg U) ((shift x.val).cfg U) s i))
  have b (z : T → Choices n J) :
      Real.exp (patchSum G T (multiplier s R z * U)) = ∏ x, f x (z x) := by
    rw [patchSum,←Finset.sum_coe_sort,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro x _
    apply congrArg Real.exp
    apply g
    intro l h
    change multiplier s R z ((shift x.val).links l) * U ((shift x.val).links l) = _
    rw [multiplier_on w R z x h,randomize_on _ _ s _ l h]
    rfl
  simp_rw [b]
  rw [avg_prod f]
  have t (x : T) : 0 ≤ avg (f x) := avg_nonneg fun _ => (Real.exp_pos _).le
  have h (x : T) : avg (f x) ≤ C := a x.val ((shift x.val).cfg U)
  refine (Finset.prod_le_prod (fun x _ => t x) (fun x _ => h x)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  exact pow_le_pow_right₀ c (T.card_le_univ.trans_eq (by simp [Site];ring))

end ExactContacts.Fluctuation
