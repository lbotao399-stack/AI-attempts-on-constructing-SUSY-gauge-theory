import TargetReconstruction.Words.Nodes
import SchwartzKernel.Kernel

/-!
We express a locally bounded multilinear map by integrating its values on atoms.
A smooth cutoff gives a globally bounded map, and the small window makes the
coefficients vanish outside the region where the cutoff is one on each atom.
-/

namespace TargetReconstruction.Words.Rebuild
open Complex MeasureTheory Filter Paper TargetReconstruction.Periodic SchwartzKernel
open scoped Topology ContDiff SchwartzMap
noncomputable section

variable {k : ℕ} {ρ : ℝ}

theorem window (hρ : 0 < ρ) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Metric.closedBall 0 (ρ/4) ∧
      ∫ x, g x * g x = 1 := by
  let φ : ContDiffBump (0 : Space) := ⟨ρ/8, ρ/4, by positivity, by linarith⟩
  have c : Continuous fun x => φ x * φ x := φ.continuous.mul φ.continuous
  have I : 0 < ∫ x, φ x * φ x := by
    refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (φ.hasCompactSupport.mul_left) (fun x => mul_self_nonneg _) (x := 0) ?_
    have : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    rw [this]; norm_num
  set r := ∫ x, φ x * φ x with hr
  have hs : ContDiff ℝ ∞ fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)
  have hc : HasCompactSupport fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) :=
    (φ.hasCompactSupport.mul_left (f := fun _ => (√r)⁻¹)).comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero
  refine ⟨ofCompact _ hs hc, hc, ?_, ?_⟩
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h
    apply hx
    have hz := φ.zero_of_le_dist (x := x) (le_of_not_ge (mt Metric.mem_closedBall.mpr h))
    simp [ofCompact_apply, hz]
  simp only [ofCompact_apply]
  have e : ∀ x, (((√r)⁻¹ * φ x : ℝ) : ℂ) * (((√r)⁻¹ * φ x : ℝ) : ℂ) = ((r⁻¹ * (φ x * φ x) : ℝ) : ℂ) := fun x => by
    rw [← ofReal_mul]; congr 1
    have : (√r)⁻¹ * (√r)⁻¹ = r⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt I.le]
    rw [← this]; ring
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, ← hr, inv_mul_cancel₀ I.ne', ofReal_one]

private theorem localize (y : Fin k → Space) (hρ : 0 < ρ) (r : ℕ)
    (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hL : ∃ C : ℝ, ∀ g, Near y ρ g → ‖L g‖ ≤ C * ∏ j, size r (g j)) :
    ∃ (W : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) (B : ℝ), 0 ≤ B ∧
      (∀ f, ‖W f‖ ≤ B * ∏ j, sn r (f j)) ∧
      ∀ f, Near y (3*ρ/4) f → W f = L f := by
  let φ : ContDiffBump (0 : Space) := ⟨3*ρ/4, ρ, by positivity, by linarith⟩
  let b : Test := ofCompact (fun x => (φ x : ℂ)) (ofRealCLM.contDiff.comp φ.contDiff)
    (φ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero)
  let T (j : Fin k) : Test →ₗ[ℂ] Test :=
    { toFun := cut b (y j)
      map_add' := fun f g => by ext x; simp [cut_apply, add_mul]
      map_smul' := fun c f => by ext x; simp [cut_apply, mul_assoc] }
  have app (j : Fin k) (f : Test) (x : Space) : T j f x = f x * (φ (x - y j) : ℂ) := rfl
  have near (f : Fin k → Test) : Near y ρ fun j => T j (f j) := by
    intro j
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h
    apply hx
    have hd : φ.rOut ≤ dist (x - y j) 0 := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact (not_le.mp (mt Metric.mem_closedBall.mpr h)).le
    simp [app, φ.zero_of_le_dist hd]
  obtain ⟨D, hD, hcut⟩ := cut_bound b r 0
  have bd (j : Fin k) (f : Test) : size r (T j f) ≤ D * sn r f := by
    refine le_trans (b := sn r (T j f)) ?_ (by simpa [T] using hcut f (y j))
    refine Seminorm.finset_sup_apply_le (sn_nonneg _ _) fun n hn => ?_
    exact Finset.le_sup (f := schwartzSeminormFamily ℂ Space ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, Nat.le_of_lt_succ (Finset.mem_range.mp hn)⟩)) _
  obtain ⟨C,hC⟩ := hL
  refine ⟨L.compLinearMap T, |C| * D ^ k, by positivity, fun f => ?_, fun f hf => ?_⟩
  · rw [MultilinearMap.compLinearMap_apply]
    refine (hC _ (near f)).trans ?_
    calc
      _ ≤ |C| * ∏ j, (D * sn r (f j)) :=
        mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j _ => bd j _)
          (Finset.prod_nonneg fun _ _ => apply_nonneg _ _) (abs_nonneg _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  · rw [MultilinearMap.compLinearMap_apply]
    apply congrArg L
    funext j
    ext x
    rw [app]
    by_cases hx : f j x = 0
    · rw [hx, zero_mul]
    have hd : x - y j ∈ Metric.closedBall 0 φ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hf j (subset_tsupport _ hx)
    rw [φ.one_of_mem_closedBall hd, ofReal_one, mul_one]

abbrev Phase (k : ℕ) := Fin k → Space × Space

private theorem shifted {w : Test} (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/4))
    {x z : Space} (h : w (x - z) ≠ 0) : dist x z ≤ ρ/4 := by
  rw [dist_eq_norm]
  exact mem_closedBall_zero_iff.mp (hw (subset_tsupport _ h))

private theorem amb_zero {w f : Test} {y : Space} {p : Space × Space}
    (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/4))
    (hf : tsupport f ⊆ Metric.closedBall y (ρ/4))
    (hp : p.1 ∉ Metric.closedBall y (ρ/2)) : amb w f p = 0 := by
  rw [amb_eq]
  suffices ∀ x, f x * w (x - p.1) * wave (-p.2) x = 0 by
    simp_rw [this, integral_zero]
  intro x
  by_cases hx : f x = 0
  · rw [hx, zero_mul, zero_mul]
  by_cases hz : w (x - p.1) = 0
  · rw [hz, mul_zero, zero_mul]
  apply False.elim
  apply hp
  rw [Metric.mem_closedBall]
  have hd := Metric.mem_closedBall.mp (hf (subset_tsupport _ hx))
  linarith [dist_triangle p.1 x y, dist_comm p.1 x, shifted hw hz]

private theorem atoms_near {w : Test} {y : Fin k → Space} {p : Phase k}
    (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/4))
    (hp : ∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) :
    Near y (3*ρ/4) fun j => atom w (p j) := by
  intro j
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have hz : w (x - (p j).1) ≠ 0 := fun h => hx (by rw [atom_apply, h, zero_mul])
  rw [Metric.mem_closedBall]
  linarith [dist_triangle x (p j).1 (y j), shifted hw hz, Metric.mem_closedBall.mp (hp j)]

private theorem weight_bound (y : Fin k → Space) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Phase k, (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      wt (join p) ≤ B * (1 + ∑ j, ‖(p j).2‖) := by
  let e := (ee Space k).symm.toContinuousLinearMap
  refine ⟨(1 + ‖e‖ * (ρ/2 + ‖y‖)) * (1 + ‖e‖), by positivity, fun p hp => ?_⟩
  have h1 : ‖(join p).1‖ ≤ ‖e‖ * (ρ/2 + ‖y‖) := by
    refine (e.le_opNorm (fun j => (p j).1)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h := Metric.mem_closedBall.mp (hp j)
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add _ (y j)).trans (add_le_add h (norm_le_pi_norm y j))
  have h2 : ‖(join p).2‖ ≤ ‖e‖ * ∑ j, ‖(p j).2‖ := by
    refine (e.le_opNorm (fun j => (p j).2)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    exact Finset.single_le_sum (f := fun i => ‖(p i).2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  rw [mul_assoc]
  refine mul_le_mul (add_le_add_right h1 1) ?_ (by positivity) (by positivity)
  rw [add_mul, one_mul, mul_add, mul_one]
  linarith [norm_nonneg e, show 0 ≤ ∑ j, ‖(p j).2‖ by positivity]

theorem amplitude (y : Fin k → Space) (hρ : 0 < ρ) (r : ℕ)
    (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hL : ∃ C : ℝ, ∀ g, Near y ρ g → ‖L g‖ ≤ C * ∏ j, size r (g j))
    (w : Test) (hc : HasCompactSupport w) (hw : tsupport w ⊆ Metric.closedBall 0 (ρ/4))
    (h1 : ∫ x, w x * w x = 1)
    (hd : ∀ N : ℕ, ∃ C : ℝ, ∀ p : Phase k, (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      (1 + ∑ j, ‖(p j).2‖) ^ N * ‖L fun j => atom w (p j)‖ ≤ C) :
    ∃ Φ : Phase k → ℂ, Measurable Φ ∧
      (∀ N : ℕ, ∃ C : ℝ, ∀ p, wt (join p) ^ N * ‖Φ p‖ ≤ C) ∧
      ∀ g, Near y (ρ/4) g → L g = ∫ p : Phase k, (∏ j, amb w (g j) (p j)) * Φ p := by
  obtain ⟨W, C, hC, hW, eq⟩ := localize y hρ r L hL
  let S : Set (Phase k) := {p | ∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)}
  have ms : MeasurableSet S := by
    simp only [S, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => ((continuous_apply j).fst.measurable measurableSet_closedBall)
  let F (p : Phase k) := W fun j => atom w (p j)
  have he := atom_near w hc r
  have cF : Continuous F := multi_continuous (sn r) (atom w) he W C hW
  refine ⟨S.indicator F, cF.measurable.indicator ms, fun N => ?_, fun g hg => ?_⟩
  · obtain ⟨B, hB, hb⟩ := weight_bound y hρ
    obtain ⟨D, hD⟩ := hd N
    refine ⟨B ^ N * |D|, fun p => ?_⟩
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, show F p = L (fun j => atom w (p j)) from eq _ (atoms_near hw hp)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_pos _).le (hb p hp) N) (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hD p hp).trans (le_abs_self _)) (by positivity)
    · rw [Set.indicator_of_notMem hp, norm_zero, mul_zero]
      positivity
  · have rep (j : Fin k) : Rep (sn r) (atom w) ℂ (amb w (g j)) (g j) := by
      refine ⟨continuous_amb w (g j), ?_, fun A ⟨D, hD, hA⟩ => reproduce w hc (g j) h1 (clmOf A D r hD hA)⟩
      refine (integrable_sn w hc (g j) r).congr (Eventually.of_forall fun a => ?_)
      exact map_smul_eq_mul _ _ _
    have hnear : Near y (3*ρ/4) g := fun j =>
      (hg j).trans (Metric.closedBall_subset_closedBall (by linarith))
    rw [← eq g hnear, ← multi_integral (sn r) (atom w) he W C hC hW _ g rep]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]; rfl
    · obtain ⟨j,hj⟩ := not_forall.mp hp
      rw [Finset.prod_eq_zero (f := fun i => amb w (g i) (p i)) (Finset.mem_univ j) (amb_zero hw (hg j) hj), zero_smul, zero_mul]

end
end TargetReconstruction.Words.Rebuild
