import TargetReconstruction.Words.Nodes

/-!
# Rapid decay of the atom coefficients
The product rule trades each frequency factor for a derivative on the atom
or on its window. Both terms have the same polynomial growth order. We
apply the resulting estimates at the largest frequency coordinate.
-/

namespace TargetReconstruction.Words
open Paper TargetReconstruction.Periodic SchwartzKernel
open scoped Real LineDeriv
noncomputable section

namespace Decay

variable {k : ℕ} {ρ : ℝ} {y : Fin k → Space} {r : ℕ}

private def coeff (σ : Fin 4) (ξ : Space) : ℂ :=
  dwave ξ (EuclideanSpace.single σ 1)

private lemma coord_le (σ : Fin 4) (ξ : Space) : ‖ξ σ‖ ≤ ‖coeff σ ξ‖ := by
  simp [coeff, dwave, EuclideanSpace.inner_single_right, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_gt_three, abs_nonneg (ξ σ)]

private lemma product_rule (σ : Fin 4) (w : Test) (p : Space × Space) :
    coeff σ p.2 • atom w p = der σ (atom w p) - atom (der σ w) p := by
  ext1 x
  simp only [der, sub_apply, smul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, atom_apply, smul_eq_mul]
  have e : ⇑(atom w p) = (fun z => w (z - p.1)) * wave p.2 := rfl
  rw [e, fderiv_mul ((contDiff_shift w p.1).differentiable (by simp) x)
    ((contDiff_wave p.2).differentiable (by simp) x), fderiv_wave, fderiv_comp_sub]
  simp only [add_apply, smul_apply, smul_eq_mul, coeff]
  ring

private lemma support_atom {w : Test} (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/2))
    {p : Space × Space} {z : Space} (hp : p.1 ∈ Metric.closedBall z (ρ/2)) :
    tsupport (atom w p) ⊆ Metric.closedBall z ρ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have h : w (x - p.1) ≠ 0 := fun he => hx (by rw [atom_apply, he, zero_mul])
  have hx' := hw (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hx'
  rw [Metric.mem_closedBall] at hp ⊢
  linarith [dist_triangle x p.1 z]

private def freq (p : Fin k → Space × Space) := 1 + ∑ j, ‖(p j).2‖

private lemma freq_pos (p : Fin k → Space × Space) : 0 < freq p := by
  unfold freq
  positivity

private def atoms (w : Fin k → Test) (p : Fin k → Space × Space) :=
  fun j => atom (w j) (p j)

private lemma growth (y : Fin k → Space) (hρ : 0 < ρ) (r : ℕ) (w : Fin k → Test) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Fin k → Space × Space,
      (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      (∏ j, size r (atoms w p j)) ≤ B * freq p ^ (r * k) := by
  choose C hC h using fun j => atom_bound (w j) r
  let b := fun j => C j * (1 + (ρ/2 + ‖y j‖)) ^ r
  have hb (j) : 0 ≤ b j := by
    have := hC j
    unfold b
    positivity
  refine ⟨∏ j, b j, Finset.prod_nonneg fun j _ => hb j, fun p hp => ?_⟩
  calc
    _ ≤ ∏ j, b j * freq p ^ r := by
      refine Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => ?_
      have hs : size r (atoms w p j) ≤ sn r (atom (w j) (p j)) :=
        Seminorm.finset_sup_apply_le (sn_nonneg _ _) fun n hn =>
          Finset.le_sup (f := schwartzSeminormFamily ℂ Space ℂ)
            (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, by simpa using hn⟩))
            (atom (w j) (p j))
      have hy := hp j
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have h1 : 1 + ‖(p j).1‖ ≤ 1 + (ρ/2 + ‖y j‖) := by
        linarith [norm_le_norm_add_norm_sub' (p j).1 (y j)]
      have h2 : 1 + ‖(p j).2‖ ≤ freq p :=
        add_le_add le_rfl (Finset.single_le_sum (f := fun i => ‖(p i).2‖)
          (fun i _ => norm_nonneg _) (Finset.mem_univ j))
      unfold b
      rw [mul_assoc, ← mul_pow]
      exact (hs.trans (h j (p j))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (wt_pos _).le (mul_le_mul h1 h2 (by positivity) (by positivity)) _) (hC j))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_mul]

private def slot (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (i : Fin k) (σ : Fin 4) (a : ℕ) (g : Fin k → Test) :=
  L (Function.update g i ((der σ)^[a] (g i)))

private lemma trade (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (i : Fin k) (σ : Fin 4) (a : ℕ) (w : Fin k → Test) (p : Fin k → Space × Space) :
    coeff σ (p i).2 * slot L i σ a (atoms w p) =
      slot L i σ (a+1) (atoms w p) -
      slot L i σ a (atoms (Function.update w i (der σ (w i))) p) := by
  let D : Module.End ℂ Test :=
    (LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single σ 1 : Space)).toLinearMap
  let F := (L.toLinearMap (atoms w p) i).comp (D ^ a)
  have hF (u : Test) : F u = L (Function.update (atoms w p) i ((der σ)^[a] u)) := by
    rw [show F u = L.toLinearMap (atoms w p) i ((D ^ a) u) from rfl, Module.End.pow_apply]
    rfl
  have he := congrArg F (product_rule σ (w i) (p i))
  rw [map_smul, map_sub, smul_eq_mul, hF, hF, hF] at he
  have hu : atoms (Function.update w i (der σ (w i))) p =
      Function.update (atoms w p) i (atom (der σ (w i)) (p i)) := by
    funext j
    by_cases hj : j = i <;> simp [atoms, hj]
  rw [hu]
  unfold slot
  rw [Function.update_self, Function.update_idem, Function.iterate_succ_apply]
  exact he

private lemma moment (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hρ : 0 < ρ) (hL : FreeDerivatives y ρ r L) (i : Fin k) (σ : Fin 4)
    (m a : ℕ) (w : Fin k → Test) (hw : Near (fun _ => 0) (ρ/2) w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Fin k → Space × Space,
      (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      ‖coeff σ (p i).2‖ ^ m * ‖slot L i σ a (atoms w p)‖ ≤ C * freq p ^ (r * k) := by
  induction m generalizing a w with
  | zero =>
    obtain ⟨C, hC, h⟩ := hL a
    obtain ⟨B, hB, hb⟩ := growth y hρ r w
    refine ⟨C * B, by positivity, fun p hp => ?_⟩
    rw [pow_zero, one_mul, mul_assoc]
    exact (h (atoms w p) (fun j => support_atom (hw j) (hp j))).2 i σ |>.trans
      (mul_le_mul_of_nonneg_left (hb p hp) hC)
  | succ m ih =>
    let w' := Function.update w i (der σ (w i))
    have hw' : Near (fun _ => 0) (ρ/2) w' := by
      intro j
      by_cases hj : j = i
      · subst j
        unfold w'
        rw [Function.update_self]
        exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans (hw i)
      · simpa [w', hj] using hw j
    obtain ⟨A, hA, ha⟩ := ih (a+1) w hw
    obtain ⟨B, hB, hb⟩ := ih a w' hw'
    refine ⟨A+B, by positivity, fun p hp => ?_⟩
    rw [pow_succ, mul_assoc, ← norm_mul, trade, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (ha p hp) (hb p hp)

private abbrev Index (k : ℕ) := Option (Fin k × Fin 4)

private def weight (p : Fin k → Space × Space) : Index k → ℝ
  | none => 1
  | some (i, σ) => ‖coeff σ (p i).2‖

private lemma freq_bound (p : Fin k → Space × Space) (t : Index k)
    (ht : ∀ s, weight p s ≤ weight p t) :
    freq p ≤ (1 + k * 2 : ℝ) * weight p t := by
  have ht1 : 1 ≤ weight p t := ht none
  have he (j : Fin k) : ‖(p j).2‖ ≤ 2 * weight p t := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _σ : Fin 4, weight p t ^ 2 := by
        refine Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (coord_le σ (p j).2).trans (ht (some (j, σ)))
      _ = _ := by simp; ring
  calc
    _ ≤ weight p t + ∑ _j : Fin k, 2 * weight p t :=
      add_le_add ht1 (Finset.sum_le_sum fun j _ => he j)
    _ = _ := by simp; ring

private lemma weight_bound (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hρ : 0 < ρ) (hL : FreeDerivatives y ρ r L)
    (w : Test) (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/2)) (m : ℕ) (t : Index k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Fin k → Space × Space,
      (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      weight p t ^ m * ‖L (atoms (fun _ => w) p)‖ ≤ C * freq p ^ (r * k) := by
  cases t with
  | none =>
    obtain ⟨C, hC, h⟩ := hL 0
    obtain ⟨B, hB, hb⟩ := growth y hρ r (fun _ => w)
    refine ⟨C * B, by positivity, fun p hp => ?_⟩
    rw [weight, one_pow, one_mul, mul_assoc]
    exact (h (atoms (fun _ => w) p) (fun j => support_atom hw (hp j))).1.trans
      (mul_le_mul_of_nonneg_left (hb p hp) hC)
  | some t =>
    obtain ⟨i, σ⟩ := t
    simpa [weight, slot] using moment L hρ hL i σ m 0 (fun _ => w) (fun _ => hw)

end Decay

open Decay in
theorem decayNode : DecayNode := by
  intro k y ρ r L hρ hL w hw N
  let m := N + r * k
  choose C hC hc using weight_bound L hρ hL w hw m
  let A : ℝ := 1 + k * 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A ^ m * ∑ t, C t, fun p hp => ?_⟩
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (Decay.weight p) Finset.univ_nonempty
  have hf : freq p ≤ A * Decay.weight p t := freq_bound p t (fun s => ht s (Finset.mem_univ s))
  have hct : C t ≤ ∑ s, C s := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ t)
  change freq p ^ N * ‖L (atoms (fun _ => w) p)‖ ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos (freq_pos p) (r*k))
  calc
    _ = freq p ^ m * ‖L (atoms (fun _ => w) p)‖ := by
      rw [mul_right_comm, ← pow_add]
    _ ≤ (A * Decay.weight p t) ^ m * ‖L (atoms (fun _ => w) p)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos p).le hf _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hc t p hp).trans
        (mul_le_mul_of_nonneg_right hct (pow_nonneg (freq_pos p).le _))) (by positivity)

end
end TargetReconstruction.Words
