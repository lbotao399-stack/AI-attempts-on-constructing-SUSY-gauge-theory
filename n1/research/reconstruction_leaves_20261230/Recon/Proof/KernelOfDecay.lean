import Recon.Proof.Extend
import Recon.Proof.KernelOfDecay2

/-! # Node `KernelOfDecay` of `Stmt/Smooth.lean`

The windows `χ j` differ from place to place. Take one window `θ` that is 1 on all of them, and the functional `f ↦ W (χ j * f j)`. -/

noncomputable section
open scoped ContDiff SchwartzMap Topology FourierTransform
open MeasureTheory Function Metric GoT LatticeGap LatticeDag SchwartzKernel

namespace Recon.Smooth

/-- One window for finitely many tests with compact support. -/
theorem exists_common {k : ℕ} (χ : Fin k → Test) (h : ∀ j, HasCompactSupport (χ j)) :
    ∃ θ : Test, HasCompactSupport θ ∧ ∀ j x, χ j x ≠ 0 → θ x = 1 := by
  have b : Bornology.IsBounded (⋃ j, tsupport (χ j)) := (Bornology.isBounded_iUnion).2 fun j => (h j).isCompact.isBounded
  obtain ⟨R, hR⟩ := b.subset_closedBall (0 : E4)
  obtain ⟨θ, h1, -, h3⟩ := exists_window (fun _ : Fin 1 => (0 : E4)) (r := max R 1) (r' := max R 1 + 1) (by positivity) (lt_add_one _)
  refine ⟨θ 0, h1 0, fun j x hx => h3 0 x ?_⟩
  exact closedBall_subset_closedBall (le_max_left _ _) (hR (Set.mem_iUnion.2 ⟨j, subset_tsupport _ hx⟩))

theorem kernelOfDecay : KernelOfDecay := by
  intro k W m ⟨C, hC⟩ y r χ hχ one dec
  obtain ⟨θ, hθ, θ1⟩ := exists_common χ hχ
  choose L A n hA hL hn using fun j => exists_mul_bound (χ j) m
  let W' : Multil k := W.compLinearMap L
  have bd (f : Fin k → Test) : ‖W' f‖ ≤ (|C| * ∏ j, A j) * ∏ j, sn (Finset.univ.sup n) (f j) := by
    refine (hC _).trans ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun j _ => (hn j (f j)).trans ?_)
      (Finset.prod_nonneg fun _ _ => sn_nonneg _ _) (abs_nonneg C)
    exact mul_le_mul_of_nonneg_left (sn_mono (Finset.le_sup (Finset.mem_univ j)) _) (hA j)
  have wave (p : Fin k → E4) : (W' fun j => pw θ (p j)) = W fun j => atom (χ j) (0, p j) := by
    change W (fun j => L j (pw θ (p j))) = _
    congr 1; funext j; ext x
    rw [hL, pw, atom_apply, atom_apply]; simp only [sub_zero]
    by_cases hx : χ j x = 0
    · simp [hx]
    · rw [θ1 j x hx, one_mul, mul_comm]
  set F : (Fin k → E4) → ℂ := fun p => W' fun j => pw θ (p j) with hF
  have cF : Continuous F := multi_continuous (sn _) (pw θ) (pw_tendsto θ hθ _) W' _ bd
  have dF : ∀ N : ℕ, ∃ C : ℝ, ∀ p, (1 + ‖p‖) ^ N * ‖F p‖ ≤ C := by simpa only [hF, wave] using dec
  refine ⟨kern F, kern_smooth cF dF, fun f hf => ?_⟩
  have same : ∀ j x, f j x ≠ 0 → χ j x = 1 := fun j x hx => one j x (hf j (subset_tsupport _ hx))
  have e : W' f = W f := by
    change W (fun j => L j (f j)) = _
    congr 1; funext j; ext x
    rw [hL]
    by_cases hx : f j x = 0
    · simp [hx]
    · rw [same j x hx, mul_one]
  rw [← e, ← kern_pair cF dF f]
  refine (multi_integral (sn _) (pw θ) (pw_tendsto θ hθ _) W' _ (mul_nonneg (abs_nonneg C) (Finset.prod_nonneg fun j _ => hA j)) bd _ f
    fun j => pw_rep θ hθ (f j) (fun x => ?_) _).symm
  by_cases hx : f j x = 0
  · simp [hx]
  · rw [θ1 j x (by rw [same j x hx]; exact one_ne_zero), one_mul]

example : KernelOfDecay := kernelOfDecay

end Recon.Smooth

#print axioms Recon.Smooth.kernelOfDecay
