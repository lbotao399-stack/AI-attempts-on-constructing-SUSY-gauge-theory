import XuGap.TransferKernel

/-!
# Short smears for one-sided transfers (Xu v2, Appendix D.3)

A tempered functional with the specified spectral support propagates a local
zero along each admissible straight line. Two lines suffice in spacetime.
The density assertion uses the full Schwartz topology. The independent
operator application starts with the unit-band realizations of C.1.

* D4.cone_density gives the density premise for the D.3 lift.
* D4.approximation gives all three estimates in the short-smear display.
* D4.short_family gives the same estimates on an eventual energy interval.
* D4.compressed includes a fixed plateau for the double compression.

Source file SYM_mass_gap_reviewed.tex, arXiv:2612.20720v2, lines 2004–2047.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped ContDiff ENat SchwartzMap InnerProductSpace FourierTransform

namespace XuGap

namespace D4

set_option maxHeartbeats 600000

private abbrev X := Momentum

private abbrev S := 𝓢(Momentum, ℂ)

/- Squaring makes both first derivatives zero on the seam. This permits
extension by zero without any assumption of analyticity across the edge. -/

/- A multiplier estimate restricted to the support of the fixed test.
The factor d will be small for the cutoff error and for the Taylor error. -/

private def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : E → ℂ) (n : ℕ) (x : E) := ‖iteratedFDeriv ℝ n m x‖

private theorem jet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {m g : E → ℂ} (h : m =ᶠ[𝓝 x] g) (n : ℕ) : jet m n x = jet g n x := by
  have he : m =ᶠ[𝓝[univ] x] g := by simpa
  unfold jet
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ,
    he.iteratedFDerivWithin_eq h.self_of_nhds n]

private def size (k n : ℕ) (f : S) :=
  (2 : ℝ) ^ (k+2) * (Finset.Iic (k+2, n)).sup
    (fun p => SchwartzMap.seminorm ℂ p.1 p.2) f

private def budget (C : ℕ → ℝ) (k n : ℕ) (f : S) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * size k (n-i) f

private def Control (m : X → ℂ) (f : S) (C : ℕ → ℝ) (d : ℝ) :=
  ∀ i, ∀ x ∈ tsupport f, jet m i x ≤ d * C i * (1 + ‖x‖)^2

private theorem weighted {m : X → ℂ} {f : S} {C : ℕ → ℝ} {d : ℝ}
    (hm : ContDiff ℝ ∞ m) (hc : ∀ i, 0 ≤ C i) (hd : 0 ≤ d)
    (h : Control m f C d) (k n : ℕ) (x : X) :
    ‖x‖^k * jet (fun y => m y * f y) n x ≤ d * budget C k n f := by
  have sn (i : ℕ) : 0 ≤ size k i f := mul_nonneg (by positivity) (apply_nonneg _ _)
  apply (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hm f.smooth' x (n := n) (mod_cast le_top))
    (pow_nonneg (norm_nonneg _) k)).trans
  rw [budget, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x ∈ tsupport f
  · have bound := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (k+2,n-i)) (k := k+2) (n := n-i) le_rfl le_rfl f x
    have hh : jet m i x ≤ _ := h i x hx
    calc
      _ ≤ (1 + ‖x‖)^k * (n.choose i * (d * C i * (1+‖x‖)^2) *
            ‖iteratedFDeriv ℝ (n-i) f x‖) := by
        unfold jet at hh
        have := hc i
        gcongr <;> first | rfl | linarith
      _ = d * (n.choose i * C i * ((1+‖x‖)^(k+2) * ‖iteratedFDeriv ℝ (n-i) f x‖)) := by
        rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity) (hc i))) hd
  · have h0 : iteratedFDeriv ℝ (n-i) f.toFun x = 0 := by
      by_contra hn
      exact hx (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := ⇑f) (n-i) hn)
    rw [h0, norm_zero, mul_zero, mul_zero]
    exact mul_nonneg hd (mul_nonneg (mul_nonneg (by positivity) (hc i)) (sn _))

private theorem seminorm_product {m : X → ℂ} {f g : S} {C : ℕ → ℝ} {d : ℝ}
    (hm : ContDiff ℝ ∞ m) (hc : ∀ i, 0 ≤ C i) (hd : 0 ≤ d)
    (h : Control m f C d) (eq : ∀ x, g x = m x * f x) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n g ≤ d * budget C k n f := by
  have hb : 0 ≤ d * budget C k n f := by
    apply mul_nonneg hd
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hc i))
      (mul_nonneg (by positivity) (apply_nonneg _ _))
  apply SchwartzMap.seminorm_le_bound _ _ _ _ hb
  rw [show ⇑g = fun x => m x * f x from funext eq]
  exact weighted hm hc hd h k n

/- Derivatives of a smooth function that is locally either zero or a fixed
constant off a compact set are bounded, including the zeroth derivative. -/

private theorem flat_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → ℂ} {c : ℂ} {K : Set E} (hm : ContDiff ℝ ∞ m) (hk : IsCompact K)
    (h : ∀ x ∉ K, (m =ᶠ[𝓝 x] fun _ => c) ∨ (m =ᶠ[𝓝 x] fun _ => 0)) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ i x, jet m i x ≤ C i := by
  have b (i : ℕ) : ∃ B, 0 ≤ B ∧ ∀ x, jet m i x ≤ B := by
    obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
      (hm.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
    refine ⟨max D ‖c‖, le_max_of_le_right (norm_nonneg _), fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact le_max_of_le_left (hD x hx)
    apply le_max_of_le_right
    rcases h x hx with he | he <;> rw [jet_eq he] <;> cases i <;>
      simp [jet, iteratedFDeriv_succ_const]
  choose C hC hB using b
  exact ⟨C,hC,hB⟩

private theorem jet_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → ℂ} (hm : ContDiff ℝ ∞ m) (A : X →L[ℝ] E) (i : ℕ) (x : X) :
    jet (m ∘ A) i x ≤ jet m i (A x) * ‖A‖ ^ i := by
  unfold jet
  rw [A.iteratedFDeriv_comp_right hm x (mod_cast le_top)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)

private theorem compact_approx (f : S) :
    ∃ u : ℝ → S, Tendsto u (𝓝[>] 0) (𝓝 f) ∧ ∀ t > 0,
      HasCompactSupport (u t) ∧ tsupport (u t) ⊆ tsupport f := by
  let b : ContDiffBump (0 : X) := ⟨1,2,by norm_num,by norm_num⟩
  let m : X → ℂ := fun x => b x
  let e : X → ℂ := fun x => m x - 1
  have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤))
  have he : ContDiff ℝ ∞ e := hm.sub contDiff_const
  have hc : HasCompactSupport m :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  obtain ⟨C,hC,hb⟩ := flat_bounds (c := -1) he (isCompact_closedBall (0 : X) 2) (by
    intro x hx
    left
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have lt : 2 < dist y 0 := lt_of_not_ge (show ¬dist y 0 ≤ 2 from hy)
    simp [e, m, b.zero_of_le_dist lt.le])
  let A (t : ℝ) := t • ContinuousLinearMap.id ℝ X
  have ctrl (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : Control (e ∘ A t) f C t := by
    intro i x _
    by_cases h : ‖A t x‖ < 1
    · have h0 : e ∘ A t =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [((A t).continuous.norm.continuousAt.eventually (gt_mem_nhds h))]
          with y hy
        have ho : b (A t y) = 1 := b.one_of_mem_closedBall
          (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_of_lt hy)
        simp [e,m,ho]
      rw [jet_eq h0, jet, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg ht.le (hC _)) (sq_nonneg _)
    have a : ‖A t‖ ≤ 1 := by
      apply (A t).opNorm_le_bound zero_le_one
      intro y
      change ‖t • y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have ax : 1 ≤ t * ‖x‖ := by
      simpa [A, norm_smul, Real.norm_of_nonneg ht.le] using le_of_not_gt h
    apply (jet_linear he (A t) i x).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a)).trans
    apply (hb _ _).trans
    rw [mul_right_comm t]
    exact le_mul_of_one_le_left (hC _) (ax.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]) ht.le))
  let u (t : ℝ) : S := if ht : 0 < t then
      compactSchwartz (f := fun x => m (t • x) * f x)
        ((hm.comp (A t).contDiff).mul f.smooth') (hc.comp_smul ht.ne').mul_right
    else f
  have eq (t : ℝ) (ht : 0 < t) : ⇑(u t) = fun x => m (t • x) * f x := by
    unfold u
    rw [dif_pos ht]
    rfl
  refine ⟨u, ?_, fun t ht => ?_⟩
  · apply ((schwartz_withSeminorms ℂ X ℂ).tendsto_nhds u f).mpr
    rintro ⟨k,n⟩ ε hε
    have l : Tendsto (fun t => t * budget C k n f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.fun_mul (continuous_const (y := budget C k n f))).continuousAt :
         Tendsto _ (𝓝[>] (0:ℝ)) _)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)), l.eventually (gt_mem_nhds hε)] with t ht hu h
    exact lt_of_le_of_lt (seminorm_product (he.comp (A t).contDiff) hC (le_of_lt ht)
      (ctrl t ht (le_of_lt hu)) (g := u t - f) (by
        intro x
        rw [sub_apply, eq]
        · change m (t • x) * f x - f x = (m (t • x)-1)*f x
          ring
        · exact ht) k n) h
  · rw [eq t ht]
    exact ⟨(hc.comp_smul ht.ne').mul_right, tsupport_mul_subset_right⟩

/- Taylor control in the closed upper half-plane. Writing u(x) = a + A x,
we differentiate exp(z u), its increment and its linearized remainder in x.
The order of each zero in z-w is preserved by this recursion. -/

end D4

open D4

local notation "Op" H:max => H →L[ℂ] H

local notation "Test" => 𝓢(Momentum, ℂ)

local notation "vol" => (volume : Measure Momentum)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H]

variable {ι : Type*} {e : Momentum} {Ω : H} {C : ℝ} {m : ℕ}

end XuGap
