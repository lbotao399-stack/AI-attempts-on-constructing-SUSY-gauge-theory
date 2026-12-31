import XuGap.BandColumns
import XuGap.Resolution
import XuGap.TransferKernel
import XuGap.UnitBlocks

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

private abbrev Dual := S →L[ℂ] ℂ

private def upper := {z : ℂ | 0 ≤ z.im}

/- Squaring makes both first derivatives zero on the seam. This permits
extension by zero without any assumption of analyticity across the edge. -/

private theorem edge {F : ℂ → ℂ}
    (hd : ∀ z ∈ upper, ∃ d, HasDerivWithinAt F d upper z)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, F t = 0) (t : ℝ) : F t = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hz
  let P := {z : ℂ | 0 < z.im}
  let V := {z : ℂ | -r < z.re} ∩ {z : ℂ | z.re < r}
  let G : ℂ → ℂ := fun z => if 0 ≤ z.im then F z * F z else 0
  have op : IsOpen P := isOpen_lt continuous_const Complex.continuous_im
  have ov : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have dg : DifferentiableOn ℂ G (P ∪ V) := by
    intro z hzv
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.im 0 with l | e | g
    · apply (differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds l)] with w hw
      exact if_neg (not_le.mpr hw)
    · have hv : z ∈ V := hzv.resolve_left (show ¬0 < z.im by simp [e])
      have fz : F z = 0 := by
        have eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [e])
        rw [← eq]
        exact h (by rw [dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hv)
      obtain ⟨d, dz⟩ := hd z (le_of_eq e.symm)
      have du : HasDerivWithinAt G 0 upper z := by
        have d0 : HasDerivWithinAt (fun w => F w * F w) 0 upper z := by
          simpa [fz] using dz.fun_mul dz
        exact d0.congr_of_mem (fun w hw => if_pos hw) (le_of_eq e.symm)
      have dl : HasDerivWithinAt G 0 upperᶜ z :=
        (hasDerivWithinAt_const z upperᶜ (0 : ℂ)).congr
          (fun w hw => if_neg hw) (by simp [G, fz])
      exact ((du.union dl).hasDerivAt (by simp)).differentiableAt
    · obtain ⟨d, dz⟩ := hd z g.le
      have hU : upper ∈ 𝓝 z := mem_of_superset (op.mem_nhds g)
        (fun w hw => (show 0 < w.im from hw).le)
      apply ((dz.mul dz).hasDerivAt hU).differentiableAt.congr_of_eventuallyEq
      filter_upwards [hU] with w hw
      exact if_pos hw
  have conn : IsPreconnected (P ∪ V) :=
    IsPreconnected.union Complex.I (by simp [P]) (by simp [V, hr])
      (convex_halfSpace_im_gt 0).isPreconnected
      ((convex_halfSpace_re_gt (-r)).inter (convex_halfSpace_re_lt r)).isPreconnected
  have start : G =ᶠ[𝓝 (-Complex.I)] fun _ => 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (gt_mem_nhds (show (-Complex.I).im < 0 by simp))] with z he
    exact if_neg (not_le.mpr he)
  have zero := (dg.analyticOnNhd (op.union ov)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const conn (Or.inr (by simp [V, hr])) start
  have fp : EqOn F (fun _ => 0) P := by
    intro z hzp
    have e := zero (Or.inl hzp)
    change 0 < z.im at hzp
    simpa [G, hzp.le] using e
  have cp : ContinuousOn F upper := fun z hzu => (hd z hzu).choose_spec.continuousWithinAt
  have cl : closure P = upper := Complex.closure_setOf_lt_im 0
  exact fp.of_subset_closure cp continuousOn_const
    (fun w hw => (show 0 < w.im from hw).le) cl.ge (show (t : ℂ) ∈ upper by simp [upper])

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

private def product (f : S) (m : X → ℂ) (hm : ContDiff ℝ ∞ m)
    (C : ℕ → ℝ) (hc : ∀ i, 0 ≤ C i) (h : Control m f C 1) : S where
  toFun x := m x * f x
  smooth' := hm.mul f.smooth'
  decay' k n := ⟨_, weighted hm hc zero_le_one h k n⟩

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

private theorem cutoff (f : S) (L : X →L[ℝ] ℝ) (b : ℝ) :
    ∃ g : S, (∀ x ∈ tsupport g, 0 ≤ b + L x) ∧
      ∀ x, 1 ≤ b + L x → g x = f x := by
  let m : ℝ → ℂ := fun y => Real.smoothTransition (y + b)
  have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.add contDiff_const))
  obtain ⟨C,hC,hb⟩ := flat_bounds (c := 1) hm (isCompact_Icc (a := -b) (b := 1-b)) (by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · right
      filter_upwards [gt_mem_nhds hx] with y hy
      have h : y < -b := hy
      simp [m,Real.smoothTransition.zero_of_nonpos (show y+b ≤ 0 by linarith)]
    · left
      filter_upwards [lt_mem_nhds hx] with y hy
      have h : 1-b < y := hy
      simp [m,Real.smoothTransition.one_of_one_le (show 1 ≤ y+b by linarith)])
  let D (i : ℕ) := C i * ‖L‖^i
  have hD (i : ℕ) : 0 ≤ D i := mul_nonneg (hC _) (by positivity)
  have ctrl : Control (m ∘ L) f D 1 := by
    intro i x _
    rw [one_mul]
    exact (jet_linear hm L i x).trans
      ((mul_le_mul_of_nonneg_right (hb i _) (by positivity)).trans
        (le_mul_of_one_le_right (hD i) (one_le_pow₀ (by simp))))
  refine ⟨product f (m ∘ L) (hm.comp L.contDiff) D hD ctrl, ?_, ?_⟩
  · change tsupport (fun x => m (L x) * f x) ⊆ {x | 0 ≤ b + L x}
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.add L.continuous))
    intro x hx
    change 0 ≤ b + L x
    by_contra! h
    exact hx (by simp [m, Real.smoothTransition.zero_of_nonpos (show L x + b ≤ 0 by linarith)])
  · intro x hx
    change m (L x) * f x = f x
    simp [m, Real.smoothTransition.one_of_one_le (show 1 ≤ L x+b by linarith)]

/- Taylor control in the closed upper half-plane. Writing u(x) = a + A x,
we differentiate exp(z u), its increment and its linearized remainder in x.
The order of each zero in z-w is preserved by this recursion. -/

private def wave (a : ℂ) (A : X →L[ℝ] ℂ) (z : ℂ) (x : X) :=
  Complex.exp (z * (a + A x))

private def inc (a : ℂ) (A : X →L[ℝ] ℂ) (z w : ℂ) (x : X) :=
  wave a A z x - wave a A w x

private def rem (a : ℂ) (A : X →L[ℝ] ℂ) (z w : ℂ) (x : X) :=
  inc a A z w x - (z-w) * ((a + A x) * wave a A w x)

private def times (A : X →L[ℝ] ℂ) : ℂ →L[ℝ] (X →L[ℝ] ℂ) :=
  (ContinuousLinearMap.toSpanSingleton ℂ A).restrictScalars ℝ

private theorem step {m f g : X → ℂ} {c d : ℂ} {A : X →L[ℝ] ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hm : ∀ x, fderiv ℝ m x = (c * f x + d * g x) • A) (n : ℕ) (x : X) :
    jet m (n+1) x ≤ ‖times A‖ * (‖c‖ * jet f n x + ‖d‖ * jet g n x) := by
  have e : fderiv ℝ m = times A ∘ fun y => c • f y + d • g y := funext hm
  have hf' : ContDiffAt ℝ n f x := (hf.of_le (mod_cast le_top)).contDiffAt
  have hg' : ContDiffAt ℝ n g x := (hg.of_le (mod_cast le_top)).contDiffAt
  unfold jet
  rw [← norm_iteratedFDeriv_fderiv, e, (times A).iteratedFDeriv_comp_left
    ((hf'.const_smul c).add (hg'.const_smul d)) le_rfl]
  apply ((times A).norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [iteratedFDeriv_add_apply' (hf'.const_smul c) (hg'.const_smul d),
    iteratedFDeriv_const_smul_apply' hf', iteratedFDeriv_const_smul_apply' hg']
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])

private theorem wave_smooth (a : ℂ) (A : X →L[ℝ] ℂ) (z : ℂ) :
    ContDiff ℝ ∞ (wave a A z) :=
  (contDiff_const.mul (contDiff_const.add A.contDiff)).cexp

private theorem inc_smooth (a : ℂ) (A : X →L[ℝ] ℂ) (z w : ℂ) :
    ContDiff ℝ ∞ (inc a A z w) := (wave_smooth a A z).sub (wave_smooth a A w)

private theorem rem_smooth (a : ℂ) (A : X →L[ℝ] ℂ) (z w : ℂ) :
    ContDiff ℝ ∞ (rem a A z w) :=
  (inc_smooth a A z w).sub (contDiff_const.mul
    ((contDiff_const.add A.contDiff).mul (wave_smooth a A w)))

private theorem wave_diff (a : ℂ) (A : X →L[ℝ] ℂ) (z : ℂ) (x : X) :
    HasFDerivAt (wave a A z) (wave a A z x • z • A) x :=
  (((A.hasFDerivAt.const_add a).const_mul z).cexp)

private theorem jet_rec (a : ℂ) (A : X →L[ℝ] ℂ) (z w : ℂ) (n : ℕ) (x : X) :
    jet (wave a A z) (n+1) x ≤ ‖times A‖ * (‖z‖ * jet (wave a A z) n x) ∧
    jet (inc a A z w) (n+1) x ≤ ‖times A‖ *
      (‖w‖ * jet (inc a A z w) n x + ‖z-w‖ * jet (wave a A z) n x) ∧
    jet (rem a A z w) (n+1) x ≤ ‖times A‖ *
      (‖w‖ * jet (rem a A z w) n x + ‖z-w‖ * jet (inc a A z w) n x) := by
  have di (y : X) := (wave_diff a A z y).fun_sub (wave_diff a A w y)
  refine ⟨?_, ?_, ?_⟩
  · have t := step (m := wave a A z) (A := A) (c := z) (d := 0)
      (wave_smooth a A z) (wave_smooth a A z) (fun y => by
        rw [(wave_diff a A z y).fderiv]
        simp [smul_smul, mul_comm]) n x
    simpa using t
  · apply step (inc_smooth a A z w) (wave_smooth a A z)
    intro y
    unfold inc
    rw [(di y).fderiv]
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  · apply step (rem_smooth a A z w) (inc_smooth a A z w)
    intro y
    have dr := (di y).fun_sub (((A.hasFDerivAt.const_add a).fun_mul (wave_diff a A w y)).const_mul (z-w))
    unfold rem inc
    rw [dr.fderiv]
    ext v
    simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul]
    ring

private theorem exp_errors (u v : ℂ) (h : ‖Complex.exp u‖ ≤ 1) (k : ‖Complex.exp v‖ ≤ 1) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 2 * ‖u-v‖ ∧
    ‖Complex.exp u - Complex.exp v - (u-v) * Complex.exp v‖ ≤ 3 * ‖u-v‖^2 := by
  rcases le_total ‖u-v‖ 1 with l | l
  · constructor
    · have e : Complex.exp u - Complex.exp v = (Complex.exp (u-v)-1) * Complex.exp v := by
        rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
      rw [e,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) k).trans (Complex.norm_exp_sub_one_le l)
    · have t := Complex.exp_bound_sq v (u-v) l
      rw [add_sub_cancel, smul_eq_mul] at t
      exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have b := (norm_sub_le (Complex.exp u) (Complex.exp v)).trans (add_le_add h k)
    refine ⟨by linarith, (norm_sub_le _ _).trans ?_⟩
    rw [norm_mul]
    have t := mul_le_of_le_one_right (norm_nonneg (u-v)) k
    nlinarith

private theorem estimates (a : ℂ) (A : X →L[ℝ] ℂ) (f : S)
    (h : ∀ z ∈ upper, ∀ x ∈ tsupport f, ‖wave a A z x‖ ≤ 1)
    (R : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
    ∀ z ∈ upper, ‖z‖ ≤ R → ∀ w ∈ upper, ‖w‖ ≤ R →
      Control (wave a A z) f C 1 ∧ Control (rem a A z w) f C (‖z-w‖^2) := by
  have b (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ z ∈ upper, ‖z‖ ≤ R → ∀ w ∈ upper, ‖w‖ ≤ R → ∀ x ∈ tsupport f,
      jet (wave a A z) n x ≤ c * (1+‖x‖)^2 ∧
      jet (inc a A z w) n x ≤ ‖z-w‖ * c * (1+‖x‖)^2 ∧
      jet (rem a A z w) n x ≤ ‖z-w‖^2 * c * (1+‖x‖)^2 := by
    induction n with
    | zero =>
      let B := ‖a‖ + ‖A‖ + 1
      have bp : 1 ≤ B := by unfold B; linarith [norm_nonneg a, norm_nonneg A]
      have bp' : 0 ≤ B := zero_le_one.trans bp
      refine ⟨3 * B^2, by positivity, ?_⟩
      intro z hz _ w hw _ x hx
      let u := a + A x
      have hx' : 1 ≤ 1+‖x‖ := by simp
      have bk : ‖u‖ ≤ B * (1+‖x‖) := by
        apply (norm_add_le a (A x)).trans
        unfold B
        nlinarith [A.le_opNorm x, norm_nonneg A, norm_nonneg x,
          mul_nonneg (norm_nonneg a) (norm_nonneg x)]
      have bk' : 1 ≤ B * (1+‖x‖) := one_le_mul_of_one_le_of_one_le bp hx'
      obtain ⟨d,e⟩ := exp_errors (z*u) (w*u) (h _ hz _ hx) (h _ hw _ hx)
      rw [← sub_mul, norm_mul] at d e
      rw [show (z-w)*u*Complex.exp (w*u) = (z-w)*(u*Complex.exp (w*u)) by ring] at e
      simp only [jet, norm_iteratedFDeriv_zero]
      refine ⟨(h _ hz _ hx).trans ?_, d.trans ?_, e.trans ?_⟩
      · rw [mul_assoc, ← mul_pow]
        nlinarith [one_le_pow₀ (n := 2) bk']
      · calc
          _ ≤ 2 * (‖z-w‖ * (B^2 * (1+‖x‖)^2)) := by
            rw [← mul_pow]
            gcongr
            exact bk.trans (le_self_pow₀ bk' (by norm_num))
          _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (z-w)) (mul_nonneg (sq_nonneg B) (sq_nonneg (1+‖x‖)))]
      · calc
          _ ≤ 3 * (‖z-w‖ * (B*(1+‖x‖)))^2 := by gcongr
          _ = _ := by ring
    | succ n ih =>
      obtain ⟨c,hc,ih⟩ := ih
      refine ⟨‖times A‖ * ((R+1)*c), by positivity, ?_⟩
      intro z hz lz w hw lw x hx
      obtain ⟨p,d,e⟩ := ih z hz lz w hw lw x hx
      obtain ⟨p',d',e'⟩ := jet_rec a A z w n x
      refine ⟨p'.trans ?_,d'.trans ?_,e'.trans ?_⟩
      · calc
          _ ≤ ‖times A‖ * ((R+1) * (c * (1+‖x‖)^2)) := by
            gcongr
            · exact norm_nonneg _
            · exact le_add_of_le_of_nonneg lz zero_le_one
          _ = _ := by ring
      · calc
          _ ≤ ‖times A‖ * (R * (‖z-w‖ * c * (1+‖x‖)^2) +
              ‖z-w‖ * (c * (1+‖x‖)^2)) := by gcongr; exact norm_nonneg _
          _ = _ := by ring
      · calc
          _ ≤ ‖times A‖ * (R * (‖z-w‖^2 * c * (1+‖x‖)^2) +
              ‖z-w‖ * (‖z-w‖ * c * (1+‖x‖)^2)) := by gcongr; exact norm_nonneg _
          _ = _ := by ring
  choose C hC hc using b
  refine ⟨C,hC,fun z hz lz w hw lw => ⟨?_,?_⟩⟩
  · intro i x hx
    rw [one_mul]
    exact (hc i z hz lz w hw lw x hx).1
  · exact fun i x hx => (hc i z hz lz w hw lw x hx).2.2

private theorem extend_wave (a : ℂ) (A : X →L[ℝ] ℂ) (f : S)
    (h : ∀ z ∈ upper, ∀ x ∈ tsupport f, ‖wave a A z x‖ ≤ 1) (T : Dual) :
    ∃ W : ℂ → S, (∀ z ∈ upper, ∀ x, W z x = wave a A z x * f x) ∧
      ∀ w ∈ upper, ∃ d, HasDerivWithinAt (fun z => T (W z)) d upper w := by
  have ex (z : ℂ) : ∃ g : S, z ∈ upper → ∀ x, g x = wave a A z x * f x := by
    by_cases hz : z ∈ upper
    · obtain ⟨C,hC,b⟩ := estimates a A f h ‖z‖ (norm_nonneg _)
      exact ⟨product f _ (wave_smooth a A z) C hC (b z hz le_rfl z hz le_rfl).1,
        fun _ _ => rfl⟩
    · exact ⟨0,fun H => (hz H).elim⟩
  choose W hw using ex
  refine ⟨W,hw,?_⟩
  intro w hwu
  let D : S := a • W w + SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    A.hasTemperateGrowth (W w)
  have ed (x : X) : D x = ((a + A x) * wave a A w x) * f x := by
    change a * W w x + W w x * A x = _
    rw [hw w hwu]
    ring
  let Z := 𝓝[upper \ {w}] w
  let Q (z : ℂ) : S := (z-w)⁻¹ • (W z - W w)
  have t : Tendsto Q Z (𝓝 D) := by
    obtain ⟨C,hC,b⟩ := estimates a A f h (‖w‖+1) (by positivity)
    have l : Tendsto (fun z : ℂ => z) Z (𝓝 w) := nhdsWithin_le_nhds
    apply ((schwartz_withSeminorms ℂ X ℂ).tendsto_nhds Q D).mpr
    rintro ⟨k,n⟩ ε hε
    have ht : Tendsto (fun z : ℂ => ‖z-w‖ * budget C k n f) Z (𝓝 0) := by
      simpa using ((l.sub_const w).norm.mul_const (budget C k n f))
    filter_upwards [self_mem_nhdsWithin, l.norm.eventually
      (gt_mem_nhds (show ‖w‖ < ‖w‖+1 by linarith)), ht.eventually (gt_mem_nhds hε)]
      with z hz lz small
    have hne : z-w ≠ 0 := sub_ne_zero.mpr hz.2
    have eq (x : X) : ((z-w) • (Q z - D)) x = rem a A z w x * f x := by
      rw [smul_sub, show (z-w) • Q z = W z - W w from smul_inv_smul₀ hne _,
        sub_apply, sub_apply, smul_apply, ed,
        hw z hz.1, hw w hwu, rem, inc, smul_eq_mul]
      ring
    have p := seminorm_product (rem_smooth a A z w) hC (sq_nonneg _)
      (b _ hz.1 (le_of_lt lz) w hwu (by linarith)).2 eq k n
    rw [map_smul_eq_mul, pow_two, mul_assoc] at p
    exact lt_of_le_of_lt (le_of_mul_le_mul_left p (norm_pos_iff.mpr hne)) small
  refine ⟨T D, hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  apply (T.continuous.continuousAt.tendsto.comp t).congr'
  exact Eventually.of_forall fun z => by simp [Q, slope_def_module]

end D4

open D4

/-- The time component is the pairing with a chosen unit axis e. -/
private def D4.future (e : Momentum) : Set Momentum :=
  {p | ‖p - ⟪e,p⟫_ℝ • e‖ ≤ ⟪e,p⟫_ℝ}

/-- The translated cone V₊ - 2e in physical transfer coordinates. -/
private def D4.cone (e : Momentum) : Set Momentum :=
  {p | ‖p - ⟪e,p⟫_ℝ • e‖ ≤ ⟪e,p⟫_ℝ + 2}

/-- Convert exp(i k·x) into Mathlib's negative Fourier phase. -/
private def D4.frequency (k : Momentum) : Momentum := (-(2*Real.pi)⁻¹) • k

/-- Compact Fourier support, including its boundary, misses the translated cone. -/
private def D4.Avoids (e : Momentum) (h : 𝓢(Momentum, ℂ)) : Prop :=
  HasCompactSupport (𝓕 (⇑h)) ∧ ∀ k ∈ cone e, frequency k ∉ tsupport (𝓕 (⇑h))

theorem D4.transfer_in_cone {e p q : Momentum} (hp : p ∈ future e) (hq : q ∈ future e)
    (h1 : ⟪e,q⟫_ℝ ≤ 1) : p - q ∈ cone e := by
  change ‖p - ⟪e,p⟫_ℝ • e‖ ≤ _ at hp
  change ‖q - ⟪e,q⟫_ℝ • e‖ ≤ _ at hq
  change ‖p-q - ⟪e,p-q⟫_ℝ • e‖ ≤ ⟪e,p-q⟫_ℝ + 2
  rw [inner_sub_right, sub_smul,
    show p-q - (⟪e,p⟫_ℝ • e - ⟪e,q⟫_ℝ • e) =
      (p - ⟪e,p⟫_ℝ • e) - (q - ⟪e,q⟫_ℝ • e) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

private def line (e v : X) : Prop :=
  ∃ b : ℝ, ∀ k ∈ cone e, 2 ≤ b + ⟪v,k⟫_ℝ

private theorem split_line {e : X} (he : ‖e‖ = 1) (x : X) :
    ∃ u v, line e u ∧ line e v ∧ x = u - v := by
  have b (k : X) (hk : k ∈ cone e) :
      -2 ≤ ⟪e,k⟫_ℝ ∧ ‖k‖ ≤ 2*⟪e,k⟫_ℝ + 6 := by
    change ‖k - ⟪e,k⟫_ℝ • e‖ ≤ ⟪e,k⟫_ℝ + 2 at hk
    have l : -2 ≤ ⟪e,k⟫_ℝ := by linarith [norm_nonneg (k - ⟪e,k⟫_ℝ • e)]
    have h := norm_add_le (k - ⟪e,k⟫_ℝ • e) (⟪e,k⟫_ℝ • e)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, he, mul_one] at h
    exact ⟨l, by rcases le_total 0 ⟪e,k⟫_ℝ with h0|h0
                 · rw [abs_of_nonneg h0] at h; linarith
                 · rw [abs_of_nonpos h0] at h; linarith⟩
  let v := (2*‖x‖) • e
  refine ⟨x+v, v, ⟨2+6*‖x‖, ?_⟩, ⟨2+4*‖x‖, ?_⟩, (add_sub_cancel_right _ _).symm⟩
  · intro k hk
    unfold v
    rw [inner_add_left, real_inner_smul_left]
    have h := (neg_le_abs ⟪x,k⟫_ℝ).trans (abs_real_inner_le_norm x k)
    nlinarith [mul_le_mul_of_nonneg_left (b k hk).2 (norm_nonneg x)]
  · intro k hk
    unfold v
    rw [real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left (b k hk).1 (norm_nonneg x)]

private def shift (f : S) (hf : HasCompactSupport f) (v : X) : S :=
  compactSchwartz (f := fun y => f (y + -v))
    (f.smooth'.comp (contDiff_id.add contDiff_const))
    (hf.comp_homeomorph (Homeomorph.addRight (-v)))

private theorem shift_compact (f : S) (hf : HasCompactSupport f) (v : X) :
    HasCompactSupport (shift f hf v) := hf.comp_homeomorph (Homeomorph.addRight (-v))

private theorem shift_mem {f : S} {hf : HasCompactSupport f} {v y : X}
    (hy : y ∈ tsupport (shift f hf v)) : y - v ∈ tsupport f := by
  have h : tsupport (shift f hf v) ⊆ (fun y => y-v) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    exact fun _ h => subset_closure h
  exact h hy

private def linearPhase (v : X) := (-(2*Real.pi)) • innerSL ℝ v

private theorem pairing (v k : X) : linearPhase v (frequency k) = ⟪v,k⟫_ℝ := by
  change -(2*Real.pi) * ⟪v, (-(2*Real.pi)⁻¹) • k⟫_ℝ = _
  rw [real_inner_smul_right]
  field_simp [Real.pi_ne_zero]

private abbrev FT : S ≃L[ℂ] S := FourierTransform.fourierCLE ℂ S

private theorem phase_shift (f : S) (hf : HasCompactSupport f) (v : X) (t : ℝ) (x : X) :
    FT (shift f hf (t • v)) x =
      Complex.exp (↑t * (↑(linearPhase v x) * Complex.I)) * FT f x := by
  have e := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ X) (⇑f) (-(t • v))) x
  change FT (shift f hf (t • v)) x = Real.fourierChar ⟪-(t • v),x⟫_ℝ • FT f x at e
  rw [e, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_neg_left,
    real_inner_smul_left]
  change Complex.exp (↑(2*Real.pi * -(t * ⟪v,x⟫_ℝ)) * Complex.I) * _ =
    Complex.exp (↑t * (↑(-(2*Real.pi) * ⟪v,x⟫_ℝ) * Complex.I)) * _
  push_cast
  ring_nf

private theorem off_zero {T : Dual} {e : X} (ht : ∀ h, Avoids e h → T h = 0)
    (f : S) (hf : ∀ k ∈ cone e, frequency k ∉ tsupport f) : T (FT.symm f) = 0 := by
  obtain ⟨u,hu,b⟩ := compact_approx f
  have lim := ((T.continuous.comp FT.symm.continuous).tendsto f).comp hu
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  symm
  apply ht
  change HasCompactSupport (FT (FT.symm (u t))) ∧
    ∀ k ∈ cone e, frequency k ∉ tsupport (FT (FT.symm (u t)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨(b t ht').1, fun k hk h => hf k hk ((b t ht').2 h)⟩

private theorem along {T : Dual} {e v : X} (ht : ∀ h, Avoids e h → T h = 0)
    (hv : line e v) (f : S) (hf : HasCompactSupport f)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, T (shift f hf (t • v)) = 0) (t : ℝ) :
    T (shift f hf (t • v)) = 0 := by
  obtain ⟨b,hb⟩ := hv
  let L := linearPhase v
  let a := (b : ℂ) * Complex.I
  let A : X →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp L)
  obtain ⟨g,hg,eq⟩ := cutoff (FT f) L b
  have ha (x : X) : a + A x = ↑(b + L x) * Complex.I := by
    change (b:ℂ)*Complex.I + Complex.I * ↑(L x) = _
    push_cast
    ring
  have h (z : ℂ) (hz : z ∈ D4.upper) (x : X) (hx : x ∈ tsupport g) : ‖wave a A z x‖ ≤ 1 := by
    rw [wave, Complex.norm_exp, Real.exp_le_one_iff, ha]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    nlinarith [mul_nonneg (show 0 ≤ z.im from hz) (hg x hx)]
  let U := T.comp FT.symm.toContinuousLinearMap
  obtain ⟨W,hW,dW⟩ := extend_wave a A g h U
  have boundary (s : ℝ) : U (W s) = Complex.exp (s*a) * T (shift f hf (s • v)) := by
    let G := Complex.exp (s*a) • FT (shift f hf (s • v))
    have ht' : ∀ k ∈ cone e, frequency k ∉ tsupport (W s - G) := by
      intro k hk
      have l : 1 < b + L (frequency k) := by
        unfold L
        rw [pairing]
        exact lt_of_lt_of_le (by norm_num) (hb k hk)
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [((continuous_const.add L.continuous).continuousAt.eventually
        (lt_mem_nhds l))] with x hx
      change (W s - G) x = 0
      rw [sub_apply, hW _ (by simp [D4.upper]), eq _ (le_of_lt hx), wave]
      unfold G
      rw [smul_apply (F := S), phase_shift, smul_eq_mul, mul_add, Complex.exp_add]
      rw [sub_eq_zero]
      change _ = Complex.exp (↑s*a) * (Complex.exp (↑s * (↑(L x)*Complex.I)) * FT f x)
      rw [show A x = ↑(L x)*Complex.I from mul_comm _ _, mul_assoc]
    have h0 : U (W s - G) = 0 := off_zero ht _ ht'
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    change T (FT.symm (Complex.exp (s*a) • FT (shift f hf (s • v)))) = _
    rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
  have h0 := edge (F := fun z => U (W z)) dW (by
    filter_upwards [hz] with s hs
    rw [boundary, hs, mul_zero]) t
  rw [boundary] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)

private def ZeroBall (T : Dual) (y : X) (r : ℝ) : Prop :=
  ∀ f : S, tsupport f ⊆ Metric.ball y r → T f = 0

private theorem ball_compact {f : S} {y : X} {r : ℝ}
    (h : tsupport f ⊆ Metric.ball y r) : HasCompactSupport f :=
  (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _)
    (h.trans Metric.ball_subset_closedBall)

private theorem move_ball {T : Dual} {e v y : X} {r : ℝ} (hr : 0 < r)
    (ht : ∀ h, Avoids e h → T h = 0) (hv : line e v) (hb : ZeroBall T y r) (t : ℝ) :
    ZeroBall T (y + t • v) (r/2) := by
  intro f hf
  let g := shift f (ball_compact hf) (-(t • v))
  have hg : HasCompactSupport g := shift_compact _ _ _
  have b : tsupport g ⊆ Metric.ball y (r/2) := by
    intro z hz
    have a := hf (shift_mem hz)
    rw [sub_neg_eq_add, Metric.mem_ball, dist_add_right] at a
    exact a
  have h : ∀ᶠ s : ℝ in 𝓝 0, T (shift g hg (s • v)) = 0 := by
    have o : ∀ᶠ s : ℝ in 𝓝 0, ‖s • v‖ < r/2 :=
      ((continuous_id.smul continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0:ℝ) • v‖ < r/2 by simpa using half_pos hr)))
    filter_upwards [o] with s hs
    apply hb
    intro z hz
    have a := b (shift_mem hz)
    rw [Metric.mem_ball] at a ⊢
    have u := dist_triangle z (z - s • v) y
    rw [dist_eq_norm z (z - s • v), sub_sub_cancel] at u
    linarith
  have a := along ht hv g hg h t
  have eq : shift g hg (t • v) = f := by
    apply SchwartzMap.ext
    intro x
    change f (x + -(t • v) + -(-(t • v))) = f x
    rw [add_neg_cancel_right]
  rwa [eq] at a

private theorem pieces {T : Dual} {r : ℝ} (hr : 0 < r) (h : ∀ x, ZeroBall T x r)
    (s : Finset X) (f : S) (hf : tsupport f ⊆ ⋃ x ∈ s, Metric.ball x (r/2)) :
    T f = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have eq : f = 0 := by
      apply SchwartzMap.ext
      intro x
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      simpa using hf hx
    rw [eq,map_zero]
  | @insert x s _ ih =>
    let b : ContDiffBump x := ⟨r/2,3*r/4,by linarith,by linarith⟩
    let m : X → ℂ := fun z => b z
    have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤))
    have hc : HasCompactSupport m := b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
    let g : S := compactSchwartz (f := fun z => m z * f z) (hm.mul f.smooth') hc.mul_right
    have h1 : T g = 0 := by
      apply h x
      have hs : tsupport g ⊆ tsupport b := by
        apply closure_mono
        intro z hz
        exact fun h0 => hz (by change (b z : ℂ) * f z = 0; simp [show b z = 0 from h0])
      rw [b.tsupport_eq] at hs
      exact hs.trans (Metric.closedBall_subset_ball (show 3*r/4 < r by linarith))
    have h2 : T (f - g) = 0 := by
      apply ih
      intro y hy
      have fy : y ∈ tsupport f := by
        by_contra hn
        apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
        change f z - m z * f z = 0
        simp [show f z = 0 from hz]
      have cover := hf fy
      rw [Finset.set_biUnion_insert] at cover
      refine cover.resolve_left fun hit => ?_
      apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
      filter_upwards [b.eventuallyEq_one_of_mem_ball hit] with z hz
      change f z - (b z : ℂ) * f z = 0
      simp [show b z = 1 from hz]
    rwa [map_sub, h1, sub_zero] at h2

/-- One-sided Fourier support and local vanishing imply global vanishing.
The hypothesis tests only functions with compact Fourier support. -/
theorem D4.uniqueness {e : Momentum} (he : ‖e‖ = 1) {η : ℝ} (hη : 0 < η)
    (T : 𝓢(Momentum, ℂ) →L[ℂ] ℂ)
    (local_zero : ∀ f : 𝓢(Momentum, ℂ), tsupport f ⊆ Metric.ball 0 η → T f = 0)
    (outside : ∀ h, Avoids e h → T h = 0) : T = 0 := by
  have localize (x : X) : ZeroBall T x (η/2/2) := by
    obtain ⟨u,v,hu,hv,eq⟩ := split_line he x
    have a := move_ball (y := 0) hη outside hu local_zero 1
    have b := move_ball (half_pos hη) outside hv a (-1)
    simpa only [one_smul,zero_add,neg_smul,← sub_eq_add_neg,← eq] using b
  have test (f : S) (hf : HasCompactSupport f) : T f = 0 := by
    obtain ⟨s,hs⟩ := IsCompact.elim_finite_subcover hf
      (fun x : X => Metric.ball x (η/2/2/2)) (fun _ => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    exact pieces (by positivity) localize s f hs
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨u,hu,h⟩ := compact_approx f
  refine tendsto_nhds_unique ((T.continuous.tendsto f).comp hu)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (test _ (h t ht).1).symm

private theorem add_avoid {e : X} {f g : S} (hf : Avoids e f) (hg : Avoids e g) :
    Avoids e (f+g) := by
  change HasCompactSupport (FT (f+g)) ∧ ∀ k ∈ cone e, frequency k ∉ tsupport (FT (f+g))
  rw [map_add]
  refine ⟨hf.1.add hg.1,fun k hk h => ?_⟩
  rcases tsupport_add (f := ⇑(FT f)) (g := ⇑(FT g)) h with l | r
  · exact hf.2 k hk l
  · exact hg.2 k hk r

private theorem smul_avoid {e : X} {f : S} (hf : Avoids e f) (c : ℂ) :
    Avoids e (c • f) := by
  change HasCompactSupport (FT (c • f)) ∧ ∀ k ∈ cone e, frequency k ∉ tsupport (FT (c • f))
  rw [map_smul]
  have sub : tsupport (c • FT f) ⊆ tsupport (FT f) :=
    closure_mono (Function.support_const_smul_subset c (⇑(FT f)))
  exact ⟨IsCompact.of_isClosed_subset hf.1 (isClosed_tsupport _) sub,
    fun k hk h => hf.2 k hk (sub h)⟩

private theorem zero_avoid (e : X) : Avoids e 0 := by
  change HasCompactSupport (FT 0) ∧ ∀ k ∈ cone e, frequency k ∉ tsupport (FT 0)
  rw [map_zero, SchwartzMap.coeFn_zero]
  simp [HasCompactSupport,tsupport]

private def space (e : X) (η : ℝ) : Submodule ℂ S where
  carrier := {u | ∃ f h : S, tsupport f ⊆ Metric.ball 0 η ∧ Avoids e h ∧ u = f+h}
  zero_mem' := ⟨0,0,by simp [tsupport, FunLike.coe_zero],zero_avoid e,(add_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨f,h,hf,hh,rfl⟩ ⟨g,k,hg,hk,rfl⟩
    exact ⟨f+g,h+k,(tsupport_add (⇑f) (⇑g)).trans (union_subset hf hg),add_avoid hh hk, by abel⟩
  smul_mem' := by
    rintro c _ ⟨f,h,hf,hh,rfl⟩
    exact ⟨c • f,c • h,(closure_mono (Function.support_const_smul_subset c (⇑f))).trans hf,
      smul_avoid hh c, smul_add _ _ _⟩

/-- Density in the actual Schwartz topology for any positive radius.
A short test has compact support because spacetime is finite dimensional. -/
theorem D4.cone_density {e : Momentum} (he : ‖e‖ = 1) (η : ℝ) (hη : 0 < η) :
    Dense {u : 𝓢(Momentum, ℂ) | ∃ f h : 𝓢(Momentum, ℂ),
      tsupport f ⊆ Metric.ball 0 η ∧
      (HasCompactSupport (𝓕 (⇑h)) ∧ ∀ k : Momentum,
        ‖k - ⟪e,k⟫_ℝ • e‖ ≤ ⟪e,k⟫_ℝ + 2 → (-(2*Real.pi)⁻¹) • k ∉ tsupport (𝓕 (⇑h))) ∧
      u = f + h} := by
  intro g
  let M := space e η
  change g ∈ M.topologicalClosure
  by_contra hg
  obtain ⟨T,u,hu,lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (M.topologicalClosure.restrictScalars ℝ).convex M.isClosed_topologicalClosure hg
  have vanish (f : S) (hf : f ∈ M) : T f = 0 := by
    by_contra ne
    let c := ↑(u+1) / T f
    have h := hu (c • f) (M.le_topologicalClosure (M.smul_mem c hf))
    rw [map_smul, smul_eq_mul, show c*T f = ↑(u+1) from div_mul_cancel₀ _ ne] at h
    change ((↑(u+1) : ℂ)).re < u at h
    rw [Complex.ofReal_re] at h
    linarith
  have hT : T = 0 := uniqueness he hη T
    (fun f hf => vanish f ⟨f,0,hf,zero_avoid e,(add_zero f).symm⟩)
    (fun h hh => vanish h ⟨0,h,by simp [tsupport, FunLike.coe_zero],hh,(zero_add h).symm⟩)
  have h0 := hu 0 (M.le_topologicalClosure M.zero_mem)
  rw [hT, zero_apply] at h0 lt
  exact (lt.trans h0).false

/-! ## Spectral support from the two translation factors -/

local notation "Op" H:max => H →L[ℂ] H

local notation "Test" => 𝓢(Momentum, ℂ)

local notation "vol" => (volume : Measure Momentum)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Translation phase in physical coordinates. -/
private def D4.phase (x p : Momentum) : ℂ := Complex.exp (↑⟪x,p⟫_ℝ * Complex.I)

/-- Simple-function approximation on a bounded spectral band. For inverse
translations the signed frequencies belong to the reflected band. -/
private def D4.Resolved (K : Set Momentum) (L : Momentum → Op H) : Prop :=
  ∃ U : ℕ → Momentum → Op H,
    (∀ x, Tendsto (fun n => U n x) atTop (𝓝 (L x))) ∧
    (∀ n x, ‖U n x‖ ≤ 1) ∧
    ∀ n, ∃ (m : ℕ) (p : Fin m → Momentum) (P : Fin m → Op H),
      (∀ i, p i ∈ K) ∧ ∀ x, U n x = ∑ i, phase x (p i) • P i

/-- The inverse translation on the input band carries the minus sign. -/
private def D4.input (e : Momentum) := {k : Momentum | -k ∈ future e ∧ ⟪e,-k⟫_ℝ ≤ 1}

private theorem phase_cont (p : Momentum) : Continuous (fun x => phase x p) :=
  ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
    continuous_const).cexp

private theorem phase_add (x p q : Momentum) : phase x p * phase x q = phase x (p+q) := by
  simp [phase, inner_add_right, add_mul, Complex.exp_add]

private theorem phase_int (f : S) (p : X) (A : Op H) :
    Integrable (fun x => f x • (phase x p • A)) := by
  apply smear_integrable vol f ((phase_cont p).smul continuous_const) (M := ‖A‖)
  intro x
  refine (norm_smul (phase x p) A).le.trans ?_
  simp [phase,Complex.norm_exp]

theorem D4.frequency_formula (f : Test) (p : Momentum) :
    (∫ x, f x * phase x p) = 𝓕 (⇑f) (frequency p) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  have eq : -2*Real.pi * ⟪x, frequency p⟫_ℝ = ⟪x,p⟫_ℝ := by
    unfold frequency
    rw [real_inner_smul_right]
    field_simp [Real.pi_ne_zero]
  rw [eq, smul_eq_mul, mul_comm]
  rfl

variable [CompleteSpace H]

private theorem finite_value {e : X} {f : S} {K : Set X} {c : ℂ}
    (hf : ∀ p ∈ K, ∀ q ∈ input e, 𝓕 (⇑f) (frequency (p+q)) = c)
    {m n : ℕ} (p : Fin m → X) (q : Fin n → X) (P : Fin m → Op H) (Q : Fin n → Op H)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ input e) (D : Op H) :
    (∫ x, f x • ((∑ i, phase x (p i) • P i) * D * (∑ j, phase x (q j) • Q j))) =
      c • ((∑ i, phase 0 (p i) • P i) * D * (∑ j, phase 0 (q j) • Q j)) := by
  have eq (x : X) :
      (∑ i, phase x (p i) • P i) * D * (∑ j, phase x (q j) • Q j) =
      ∑ i, ∑ j, phase x (p i + q j) • (P i * D * Q j) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, phase_add, add_comm (p i)]
  simp_rw [eq, Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    phase_int _ _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => phase_int _ _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [smul_smul]
  rw [integral_smul_const, frequency_formula, hf _ (hp i) _ (hq j)]
  simp [phase]

private theorem resolved_value {e : X} {f : S} {K : Set X} {c : ℂ}
    (hf : ∀ p ∈ K, ∀ q ∈ input e, 𝓕 (⇑f) (frequency (p+q)) = c)
    {L R : X → Op H} (hl : Resolved K L) (hr : Resolved (input e) R) (D : Op H) :
    (∫ x, f x • (L x * D * R x)) = c • (L 0 * D * R 0) := by
  obtain ⟨U,lu,bu,fu⟩ := hl
  obtain ⟨V,lv,bv,fv⟩ := hr
  let G := fun n x => U n x * D * V n x
  have zz (n : ℕ) : (∫ x, f x • G n x) = c • G n 0 := by
    obtain ⟨m,p,P,hp,ep⟩ := fu n
    obtain ⟨j,q,Q,hq,eq⟩ := fv n
    unfold G
    simp_rw [ep,eq]
    exact finite_value hf p q P Q hp hq D
  have cg (n : ℕ) : Continuous (G n) := by
    obtain ⟨m,p,P,_,ep⟩ := fu n
    obtain ⟨j,q,Q,_,eq⟩ := fv n
    unfold G
    simp_rw [ep,eq]
    exact ((continuous_finsetSum _ (fun i _ => (phase_cont (p i)).smul continuous_const)).mul
      continuous_const).mul (continuous_finsetSum _
        (fun i _ => (phase_cont (q i)).smul continuous_const))
  have lim : Tendsto (fun n => ∫ x, f x • G n x) atTop
      (𝓝 (∫ x, f x • (L x * D * R x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ‖D‖)
      (fun n => (f.continuous.smul (cg n)).aestronglyMeasurable)
      (f.integrable.norm.mul_const ‖D‖) ?_ ?_
    · intro n
      filter_upwards with x
      exact (norm_smul (f x) (G n x)).le.trans
        (mul_le_mul_of_nonneg_left (block_norm _ _ _ (bu n x) (bv n x)) (norm_nonneg _))
    · filter_upwards with x
      exact (((lu x).mul_const D).mul (lv x)).const_smul _
  have t : Tendsto (fun n => c • G n 0) atTop (𝓝 (c • (L 0 * D * R 0))) :=
    (((lu 0).mul_const D).mul (lv 0)).const_smul c
  exact tendsto_nhds_unique lim (t.congr' (Eventually.of_forall (fun n => (zz n).symm)))

/-- There is no cutoff on the size of the outgoing momentum in this result. -/
theorem D4.off_cone_block {e : Momentum} {f : Test} (hf : Avoids e f)
    {L R : Momentum → Op H} (hl : Resolved (future e) L)
    (hr : Resolved (input e) R) (D : Op H) :
    (∫ x, f x • (L x * D * R x)) = 0 := by
  refine (resolved_value (f := f) (c := 0) ?_ hl hr D).trans (zero_smul _ _)
  intro p hp q hq
  exact image_eq_zero_of_notMem_tsupport (hf.2 _ (by
    simpa using transfer_in_cone hp hq.1 hq.2))

/-- Only the double compression has bounded transfer. -/
private def D4.unitBand (e : Momentum) := {p : Momentum | p ∈ future e ∧ ⟪e,p⟫_ℝ ≤ 1}

private theorem short_momentum {e p : X} (he : ‖e‖ = 1) (hp : p ∈ unitBand e) :
    ‖p‖ ≤ 2 := by
  have l : ‖p - ⟪e,p⟫_ℝ • e‖ ≤ ⟪e,p⟫_ℝ := hp.1
  have h := norm_add_le (p - ⟪e,p⟫_ℝ • e) (⟪e,p⟫_ℝ • e)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg ((norm_nonneg _).trans l), he] at h
  linarith [hp.2]

/-- A single Schwartz plateau for both unit bands and all indices. -/
theorem D4.plateau (e : Momentum) (he : ‖e‖ = 1) :
    ∃ g : Test, (∀ k : Momentum, ‖k‖ ≤ 4 → 𝓕 (⇑g) (frequency k) = 1) ∧
      ∀ (L R : Momentum → Op H), Resolved (unitBand e) L → Resolved (input e) R →
      ∀ D : Op H, (∫ x, g x • (L x * D * R x)) = L 0 * D * R 0 := by
  let r := 4 / (2*Real.pi)
  let b : ContDiffBump (0:X) := ⟨r,r+1,by unfold r; positivity,by linarith⟩
  let p : S := compactSchwartz (f := fun x => (b x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤)))
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))
  let g := FT.symm p
  have a (k : X) (hk : ‖k‖ ≤ 4) : 𝓕 (⇑g) (frequency k) = 1 := by
    change FT (FT.symm p) (frequency k) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h : ‖frequency k‖ ≤ r := by
      unfold r frequency
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2*Real.pi)⁻¹),
        div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    change (b (frequency k) : ℂ) = 1
    rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)]
    norm_num
  refine ⟨g,a,?_⟩
  intro L R hl hr D
  refine (resolved_value (f := g) (c := 1) ?_ hl hr D).trans (one_smul _ _)
  intro p hp q hq
  have hn := short_momentum (p := -q) he hq
  rw [norm_neg] at hn
  exact a _ ((norm_add_le p q).trans (by linarith [short_momentum he hp]))

variable {ι : Type*} {e : Momentum} {Ω : H} {C : ℝ} {m : ℕ}

end XuGap
