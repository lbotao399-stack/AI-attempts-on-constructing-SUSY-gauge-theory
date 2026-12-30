import Recon.Stmt.Smooth
import SchwartzKernel.Translate

/-! # Node `CutDecay` of `Stmt/Smooth.lean`: bounds on pure derivatives give decay on plane waves -/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate InnerProductSpace Real
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth
namespace Decay

variable {k : ℕ}

/-- The windows with frequencies `p`. -/
def ats (χ : Fin k → Test) (p : Fin k → E4) : Fin k → Test := fun j => atom (χ j) (0, p j)

/-- The factor that the derivative along `n` takes from a plane wave. -/
def fr (n p : E4) : ℂ := 2 * π * Complex.I * (⟪p, n⟫_ℝ : ℂ)

theorem pderiv_atom (χ : Test) (n p : E4) :
    SchwartzMap.pderivCLM ℂ n (atom χ (0, p)) = atom (SchwartzMap.pderivCLM ℂ n χ) (0, p) + fr n p • atom χ (0, p) := by
  ext x
  have h1 : DifferentiableAt ℝ (fun x => χ (x - 0)) x := (contDiff_shift χ 0).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (wave p) x := (contDiff_wave p).differentiable (by simp) x
  have h3 : fderiv ℝ (fun x => χ (x - 0)) x = fderiv ℝ χ x := by simp only [sub_zero]
  have e : (atom χ (0, p) : E4 → ℂ) = fun x => χ (x - 0) * wave p x := rfl
  rw [SchwartzMap.pderivCLM_apply, e, fderiv_mul h1 h2, h3, fderiv_wave]
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, atom_apply, SchwartzMap.pderivCLM_apply, sub_zero, dwave, fr,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply,
    smul_eq_mul, Complex.ofRealCLM_apply]
  ring

theorem supp_atom (χ : Test) (p : E4) : tsupport (atom χ (0, p)) ⊆ tsupport χ := by
  refine closure_mono fun x hx h => hx ?_
  rw [atom_apply, sub_zero, h, zero_mul]

theorem shiftT_add (v : E4) (f g : Test) : shiftT v (f + g) = shiftT v f + shiftT v g := by ext x; rfl
theorem shiftT_smul (v : E4) (c : ℂ) (f : Test) : shiftT v (c • f) = c • shiftT v f := by ext x; rfl

theorem cut_update (j i : Fin k) (v : E4) (f : Fin k → Test) (x : Test) :
    cut j v (update f i x) = update (cut j v f) i (if j ≤ i then shiftT v x else x) := by
  ext1 a
  by_cases h : a = i
  · subst h; simp [cut]
  · simp [cut, h]

theorem cut_zero (j : Fin k) (f : Fin k → Test) : cut j 0 f = f := by
  ext1 a; unfold cut; split_ifs <;> simp [shiftT_zero]

/-- A functional of a shifted family is linear in each place. -/
theorem lin (W : Multil k) (j i : Fin k) (v : E4) (f : Fin k → Test) (x x' : Test) (c : ℂ) :
    W (cut j v (update f i (x + c • x'))) = W (cut j v (update f i x)) + c * W (cut j v (update f i x')) := by
  simp only [cut_update]
  split_ifs <;> simp only [shiftT_add, shiftT_smul, W.map_update_add, W.map_update_smul, smul_eq_mul]

/-- The window at the place `i` replaced by its derivative. -/
def der (n : E4) (χ : Fin k → Test) (i : Fin k) : Fin k → Test := update χ i (SchwartzMap.pderivCLM ℂ n (χ i))

theorem ats_der (n : E4) (χ : Fin k → Test) (i : Fin k) (p : Fin k → E4) :
    ats (der n χ i) p = update (ats χ p) i (atom (SchwartzMap.pderivCLM ℂ n (χ i)) (0, p i)) := by
  ext1 a
  by_cases h : a = i
  · subst h; simp [ats, der]
  · simp [ats, der, h]

/-- The functional on moved plane waves. -/
def phi (W : Multil k) (j : Fin k) (n : E4) (p : Fin k → E4) (χ : Fin k → Test) (t : ℝ) : ℂ := W (cut j (t • n) (ats χ p))

/-- The frequency in the shift. -/
def freq (j : Fin k) (n : E4) (p : Fin k → E4) : ℂ := ∑ i ∈ Finset.univ.filter (j ≤ ·), fr n (p i)

theorem phi_deriv (hD : CutDeriv) {W : Multil k} {m : ℕ} (hW : BddBy W m) (j : Fin k) (n : E4) (p : Fin k → E4) (χ : Fin k → Test) (t : ℝ) :
    HasDerivAt (phi W j n p χ) (-(∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t) - freq j n p * phi W j n p χ t) t := by
  convert hD k W m hW j n (ats χ p) t using 1
  rw [freq, Finset.sum_mul, ← neg_add', ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : SchwartzMap.pderivCLM ℂ n (ats χ p i) = atom (SchwartzMap.pderivCLM ℂ n (χ i)) (0, p i) + fr n (p i) • ats χ p i := pderiv_atom _ _ _
  rw [e, lin, update_eq_self, phi, phi, ats_der]

theorem phi_smooth (hD : CutDeriv) {W : Multil k} {m : ℕ} (hW : BddBy W m) (j : Fin k) (n : E4) (p : Fin k → E4) (l : ℕ) :
    ∀ χ, ContDiff ℝ l (phi W j n p χ) := by
  induction l with
  | zero => exact fun χ => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (phi_deriv hD hW j n p χ t).continuousAt)
  | succ l ih =>
    intro χ
    have e : deriv (phi W j n p χ) = fun t => -(∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t) - freq j n p * phi W j n p χ t :=
      funext fun t => (phi_deriv hD hW j n p χ t).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (phi_deriv hD hW j n p χ t).differentiableAt, by simp, ?_⟩
    rw [e]
    exact (ContDiff.sum fun i _ => ih _).neg.sub (contDiff_const.mul (ih χ))

theorem phi_step (hD : CutDeriv) {W : Multil k} {m : ℕ} (hW : BddBy W m) (j : Fin k) (n : E4) (p : Fin k → E4) (l : ℕ) (χ : Fin k → Test) :
    freq j n p * iteratedDeriv l (phi W j n p χ) 0 =
      -iteratedDeriv (l + 1) (phi W j n p χ) 0 - ∑ i ∈ Finset.univ.filter (j ≤ ·), iteratedDeriv l (phi W j n p (der n χ i)) 0 := by
  have e : deriv (phi W j n p χ) = fun t => -(∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t) - freq j n p * phi W j n p χ t :=
    funext fun t => (phi_deriv hD hW j n p χ t).deriv
  have s := phi_smooth hD hW j n p l
  have hs : ContDiff ℝ l fun t => ∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t := ContDiff.sum fun i _ => s _
  have e2 : iteratedDeriv (l + 1) (phi W j n p χ) 0 =
      -(∑ i ∈ Finset.univ.filter (j ≤ ·), iteratedDeriv l (phi W j n p (der n χ i)) 0) - freq j n p * iteratedDeriv l (phi W j n p χ) 0 := by
    have h1 : (fun t => -(∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t) - freq j n p * phi W j n p χ t) =
      (fun t => -(∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t)) - freq j n p • phi W j n p χ := rfl
    have h2 : iteratedDeriv l (freq j n p • phi W j n p χ) 0 = freq j n p * iteratedDeriv l (phi W j n p χ) 0 := by
      simp only [← iteratedDerivWithin_univ]
      exact iteratedDerivWithin_const_smul (Set.mem_univ _) uniqueDiffOn_univ _ (s χ).contDiffAt.contDiffWithinAt
    have h3 : iteratedDeriv l (fun t => ∑ i ∈ Finset.univ.filter (j ≤ ·), phi W j n p (der n χ i) t) 0 =
        ∑ i ∈ Finset.univ.filter (j ≤ ·), iteratedDeriv l (phi W j n p (der n χ i)) 0 := by
      simp only [iteratedDeriv_eq_iteratedFDeriv]
      rw [iteratedFDeriv_sum fun i _ => s _]
      simp
    have h4 : ContDiff ℝ l (freq j n p • phi W j n p χ) := (contDiff_const (c := freq j n p)).mul (s χ)
    rw [iteratedDeriv_succ', e, h1, iteratedDeriv_sub hs.neg.contDiffAt h4.contDiffAt, iteratedDeriv_neg, h2, h3]
  rw [e2]; ring

theorem der_in {y : Fin k → E4} {r : ℝ} {χ : Fin k → Test} (h : In y r χ) (n : E4) (i : Fin k) : In y r (der n χ i) := by
  intro a
  by_cases e : a = i
  · subst e; rw [der, update_self]; exact (tsupport_pderiv _ _).trans (h a)
  · rw [der, update_of_ne e]; exact h a

/-- The growth in the frequencies: the exponent depends only on the seminorm. -/
theorem ats_bound (χ : Fin k → Test) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ p, ∏ j, sn m (ats χ p j) ≤ C * (1 + ‖p‖) ^ (m * k) := by
  choose C C0 hC using fun j => atom_bound (χ j) m
  refine ⟨∏ j, C j, Finset.prod_nonneg fun j _ => C0 j, fun p => ?_⟩
  calc _ ≤ ∏ j, C j * (1 + ‖p‖) ^ m := Finset.prod_le_prod (fun j _ => sn_nonneg _ _) fun j _ => (hC j _).trans <| by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos _).le ?_ _) (C0 j)
        simpa [wt] using norm_le_pi_norm p j
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

/-- The main induction: each power of the frequency costs one derivative, and the growth in `p` stays the same. -/
theorem est (hD : CutDeriv) {W : Multil k} {m : ℕ} (hW : BddBy W m) {y : Fin k → E4} {r : ℝ} {j : Fin k} {n : E4} (hB : CutBdd y r m W j n) (N : ℕ) :
    ∀ (l : ℕ) (χ : Fin k → Test), In y r χ →
      ∃ C : ℝ, ∀ p, ‖freq j n p‖ ^ N * ‖iteratedDeriv l (phi W j n p χ) 0‖ ≤ C * (1 + ‖p‖) ^ (m * k) := by
  induction N with
  | zero =>
    intro l χ h
    obtain ⟨C, hC⟩ := hB l
    obtain ⟨A, A0, hA⟩ := ats_bound χ m
    refine ⟨|C| * A, fun p => ?_⟩
    rw [pow_zero, one_mul, mul_assoc]
    refine (hC (ats χ p) fun i => (supp_atom _ _).trans (h i)).trans ?_
    exact mul_le_mul (le_abs_self C) (hA p) (Finset.prod_nonneg fun i _ => sn_nonneg _ _) (abs_nonneg C)
  | succ N ih =>
    intro l χ h
    obtain ⟨A, hA⟩ := ih (l + 1) χ h
    choose B hB' using fun i => ih l (der n χ i) (der_in h n i)
    refine ⟨A + ∑ i ∈ Finset.univ.filter (j ≤ ·), B i, fun p => ?_⟩
    rw [pow_succ, mul_assoc, ← norm_mul, phi_step hD hW, add_mul, Finset.sum_mul]
    have t : ‖-iteratedDeriv (l + 1) (phi W j n p χ) 0 - ∑ i ∈ Finset.univ.filter (j ≤ ·), iteratedDeriv l (phi W j n p (der n χ i)) 0‖ ≤
        ‖iteratedDeriv (l + 1) (phi W j n p χ) 0‖ + ∑ i ∈ Finset.univ.filter (j ≤ ·), ‖iteratedDeriv l (phi W j n p (der n χ i)) 0‖ :=
      (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add_left (norm_sum_le _ _) _)
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ?_
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (hA p) (Finset.sum_le_sum fun i _ => hB' i p)

/-- The frequencies in all shifts. -/
def freqs (n : Fin 4 → E4) : (Fin k → E4) →ₗ[ℝ] (Fin k × Fin 4 → ℝ) where
  toFun p c := ⟪∑ i ∈ Finset.univ.filter (c.1 ≤ ·), p i, n c.2⟫_ℝ
  map_add' p q := by ext c; simp [Finset.sum_add_distrib, inner_add_left]
  map_smul' a p := by ext c; simp only [Pi.smul_apply, ← Finset.smul_sum, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

theorem freq_eq (n : Fin 4 → E4) (p : Fin k → E4) (c : Fin k × Fin 4) : ‖freq c.1 (n c.2) p‖ = 2 * π * |freqs n p c| := by
  have e : freq c.1 (n c.2) p = 2 * π * Complex.I * (freqs n p c : ℂ) := by
    simp only [freq, fr, freqs, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, Complex.ofReal_sum, Finset.mul_sum]
  rw [e]; simp [abs_of_pos Real.pi_pos]

theorem freqs_ker {n : Fin 4 → E4} (hn : LinearIndependent ℝ n) : LinearMap.ker (freqs (k := k) n) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have sp : Submodule.span ℝ (Set.range n) = ⊤ := hn.span_eq_top_of_card_eq_finrank (by simp)
  have q (j : Fin k) : ∑ i ∈ Finset.univ.filter (j ≤ ·), p i = 0 := by
    set v := ∑ i ∈ Finset.univ.filter (j ≤ ·), p i with hv
    have h : ∀ w ∈ Submodule.span ℝ (Set.range n), ⟪v, w⟫_ℝ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨a, rfl⟩ := hw; exact congrFun hp (j, a)
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul a b _ hb => rw [real_inner_smul_right, hb, mul_zero]
    exact inner_self_eq_zero.1 (h v (sp ▸ Submodule.mem_top))
  have z (j : Fin k) : p j = 0 := by
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      rw [← q j, eq_comm]
      exact Finset.sum_eq_single_of_mem j (by simp) fun i hi e => ih i (lt_of_le_of_ne (Finset.mem_filter.1 hi).2 (Ne.symm e))
  exact funext z

end Decay

open Decay in
/-- **Node `CutDecay`**, from `CutDeriv`. -/
theorem cutDecay (hD : CutDeriv) : CutDecay := by
  intro k W m hW y r n hn hB χ _ hχ N
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨(1 + ‖(0 : Fin 0 → E4)‖) ^ N * ‖W fun j => atom (χ j) (0, 0)‖, fun p => by
      rw [Subsingleton.elim p 0]; exact le_of_eq (by congr 3)⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set M := N + m * k with hM
  obtain ⟨K, K0, hK⟩ := (freqs (k := k) n).exists_antilipschitzWith (freqs_ker hn)
  have z (j : Fin k) (a : Fin 4) (p : Fin k → E4) : iteratedDeriv 0 (phi W j (n a) p χ) 0 = W (ats χ p) := by
    rw [iteratedDeriv_zero, phi, zero_smul, cut_zero]
  choose C hC using fun c : Fin k × Fin 4 => est hD hW (hB c.1 c.2) M 0 χ hχ
  obtain ⟨C0, h0⟩ := est hD hW (hB ⟨0, hk⟩ 0) 0 0 χ hχ
  refine ⟨2 ^ M * (|C0| + (K : ℝ) ^ M * ∑ c, |C c|), fun p => ?_⟩
  change (1 + ‖p‖) ^ N * ‖W (ats χ p)‖ ≤ _
  set F := ‖W (ats χ p)‖ with hF
  have F0 : 0 ≤ F := norm_nonneg _
  have P : 0 < (1 + ‖p‖) ^ (m * k) := by positivity
  have b0 : F ≤ |C0| * (1 + ‖p‖) ^ (m * k) := by
    have := h0 p
    rw [z, pow_zero, one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) P.le)
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => ‖freqs n p c‖
  have s1 : ‖p‖ ≤ K * |freqs n p c| := by
    have h := hK.le_mul_dist p 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hc) K.2)
  have b1 : ‖p‖ ^ M * F ≤ (K : ℝ) ^ M * (∑ c, |C c|) * (1 + ‖p‖) ^ (m * k) := by
    have h := hC c p
    rw [z, freq_eq] at h
    have s2 : |freqs n p c| ≤ 2 * π * |freqs n p c| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    calc ‖p‖ ^ M * F ≤ (K * (2 * π * |freqs n p c|)) ^ M * F :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (s1.trans (mul_le_mul_of_nonneg_left s2 K.2)) _) F0
      _ = (K : ℝ) ^ M * ((2 * π * |freqs n p c|) ^ M * F) := by rw [mul_pow, mul_assoc]
      _ ≤ (K : ℝ) ^ M * ((∑ c, |C c|) * (1 + ‖p‖) ^ (m * k)) := by
          refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right ?_ P.le)) (by positivity)
          exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |C c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
      _ = _ := by ring
  have b2 : (1 + ‖p‖) ^ M ≤ 2 ^ M * (1 + ‖p‖ ^ M) := by
    have h : (1 + ‖p‖) ≤ 2 * max 1 ‖p‖ := by linarith [le_max_left 1 ‖p‖, le_max_right 1 ‖p‖]
    refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_choice 1 ‖p‖ with e | e <;> rw [e]
    · rw [one_pow]; linarith [pow_nonneg (norm_nonneg p) M]
    · linarith
  refine le_of_mul_le_mul_right ?_ P
  calc (1 + ‖p‖) ^ N * F * (1 + ‖p‖) ^ (m * k) = (1 + ‖p‖) ^ M * F := by rw [hM, pow_add]; ring
    _ ≤ 2 ^ M * (1 + ‖p‖ ^ M) * F := mul_le_mul_of_nonneg_right b2 F0
    _ = 2 ^ M * (F + ‖p‖ ^ M * F) := by ring
    _ ≤ 2 ^ M * (|C0| * (1 + ‖p‖) ^ (m * k) + (K : ℝ) ^ M * (∑ c, |C c|) * (1 + ‖p‖) ^ (m * k)) :=
        mul_le_mul_of_nonneg_left (add_le_add b0 b1) (by positivity)
    _ = _ := by ring

example : CutDeriv → CutDecay := cutDecay

end Recon.Smooth
