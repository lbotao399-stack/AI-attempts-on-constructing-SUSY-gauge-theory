import LevelFlow.Left
import ReadingFit.Prices

/-! Read equation (5) on the computed coefficients. There is no prior estimate on the full matrix over several positions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

structure Five (T : Tests X V) (B : Family V X) (b : ℕ → ℂ)
    (H : ∀ n, Module.End ℂ (V n)) (ε : ℝ) (s : ℕ) : Prop where
  nonneg : 0 ≤ ε
  leading : ∀ n, 0 < n → n ≤ s → ∀ x : V n,
    ‖b n • mainBlock T B n x - H n x‖ ≤ ε * ‖x‖
  lower : ∀ n, 0 < n → n ≤ s → ∀ x : V n, ∀ j : Menu false n,
    ‖b n • restBlock T B n x j‖ ≤ ε * ‖x‖

def Reference (H : ∀ n, Module.End ℂ (V n)) (C : ℝ) (s : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ s → ∀ x : V n, ‖x‖ ≤ C * ‖H n x‖

variable {T : Tests X V} {B : Family V X} {s : ℕ}
  {b : ℕ → ℂ} {H : ∀ n, Module.End ℂ (V n)} {ε C : ℝ}

theorem Five.success [∀ n, FiniteDimensional ℂ (V n)] (p : Five T B b H ε s)
    (v : Reference H C s) (c : 0 ≤ C) (u : C * ε ≤ 1/2) : T.works B s := by
  apply T.success
  intro k a
  exact ⟨H (k+1),b (k+1),C,ε,c,u,v _ (Nat.succ_pos k) a,p.leading _ (Nat.succ_pos k) a⟩

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem Reference.rows (v : Reference H C s) (c : 0 ≤ C) (a : d ≤ s) (x : Rows V ι d) :
    ‖x‖ ≤ C * ‖action H ι d x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg c (norm_nonneg _))).mpr
  intro i
  exact (v _ (pos i) ((small i).trans a) (x i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (action H ι d x) i) c)

end LevelFlow

#print axioms LevelFlow.Five.success
#print axioms LevelFlow.Reference.rows
