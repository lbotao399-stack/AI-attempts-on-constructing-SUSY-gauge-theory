import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # `LocalGroup`: smoothness and the growth of the derivatives

`v : J → H` such that `⟪v s, v t⟫` is a smooth function of `s + t`. Then `v` has derivatives of all orders in norm. With `v⁽ⁿ⁾` for the `n`-th
one, `⟪v⁽ᵐ⁾ s, v⁽ⁿ⁾ t⟫` depends only on `s + t` and `m + n`. So the even derivatives of `⟪v s, v t⟫` are positive, and this bounds them by
Taylor's formula. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate ContDiff
open Filter Complex Set

namespace Recon.Jet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The scalar product of `u s` and `v t` depends only on `s + t`. -/
def Dep (I J : Set ℝ) (u v : ℝ → H) : Prop :=
  ∀ s ∈ I, ∀ s' ∈ I, ∀ t ∈ J, ∀ t' ∈ J, s + t = s' + t' → ⟪u s, v t⟫_ℂ = ⟪u s', v t'⟫_ℂ

theorem Dep.symm {I J : Set ℝ} {u v : ℝ → H} (h : Dep I J u v) : Dep J I v u := fun s hs s' hs' t ht t' ht' e => by
  rw [← inner_conj_symm, h t ht t' ht' s hs s' hs' (by linarith), inner_conj_symm]

theorem deriv_left {u : ℝ → H} {u' : H} {s : ℝ} (h : HasDerivAt u u' s) (y : H) : HasDerivAt (fun s => ⟪u s, y⟫_ℂ) ⟪u', y⟫_ℂ s := by
  simpa using h.inner ℂ (hasDerivAt_const s y)

theorem deriv_right {u : ℝ → H} {u' : H} {s : ℝ} (h : HasDerivAt u u' s) (y : H) : HasDerivAt (fun s => ⟪y, u s⟫_ℂ) ⟪y, u'⟫_ℂ s := by
  simpa using (hasDerivAt_const s y).inner ℂ h

theorem near {J : Set ℝ} (oJ : IsOpen J) {s : ℝ} (hs : s ∈ J) : ∀ᶠ h : ℝ in 𝓝 0, s + h ∈ J :=
  ((continuous_const.add continuous_id).tendsto' 0 s (add_zero s)).eventually (oJ.mem_nhds hs)

theorem at_zero {u : ℝ → H} {u' : H} {s : ℝ} (h : HasDerivAt u u' s) : HasDerivAt (fun x => u (s + x)) u' 0 :=
  HasDerivAt.comp_const_add s 0 (by rwa [add_zero])

section
variable {I J : Set ℝ} {u u' v v' : ℝ → H}

theorem Dep.left (d : Dep I J u v) (oI : IsOpen I) (hu : ∀ s ∈ I, HasDerivAt u (u' s) s) : Dep I J u' v := fun s hs s' hs' t ht t' ht' e =>
  (deriv_left (at_zero (hu s hs)) (v t)).unique <| (deriv_left (at_zero (hu s' hs')) (v t')).congr_of_eventuallyEq <| by
    filter_upwards [near oI hs, near oI hs'] with h h1 h2
    exact d _ h1 _ h2 _ ht _ ht' (by linarith)

theorem Dep.right (d : Dep I J u v) (oJ : IsOpen J) (hv : ∀ s ∈ J, HasDerivAt v (v' s) s) : Dep I J u v' := (d.symm.left oJ hv).symm

theorem Dep.swap (d : Dep I J u v) (oI : IsOpen I) (oJ : IsOpen J) (hu : ∀ s ∈ I, HasDerivAt u (u' s) s) (hv : ∀ s ∈ J, HasDerivAt v (v' s) s)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ J) : ⟪u' s, v t⟫_ℂ = ⟪u s, v' t⟫_ℂ :=
  (deriv_left (at_zero (hu s hs)) (v t)).unique <| (deriv_right (at_zero (hv t ht)) (u s)).congr_of_eventuallyEq <| by
    filter_upwards [near oI hs, near oJ ht] with h h1 h2
    exact d _ h1 _ hs _ ht _ h2 (by ring)

end

/-- The second difference quotient of a smooth function converges. -/
theorem second_quotient {J : Set ℝ} (oJ : IsOpen J) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ J) {s : ℝ} (hs : s ∈ J) :
    ∃ L, Tendsto (fun p : ℝ × ℝ => (p.1 * p.2)⁻¹ • (φ (s + p.1 + p.2) - φ (s + p.2) - (φ (s + p.1) - φ s))) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨h1, h2⟩ := (contDiffOn_infty_iff_deriv_of_isOpen oJ).1 hφ
  have st := (h2.contDiffAt (oJ.mem_nhds hs)).hasStrictDerivAt (by simp)
  refine ⟨deriv (deriv φ) s, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have o := st.isLittleO.def (half_pos hε)
  rw [Metric.eventually_nhds_iff] at o
  obtain ⟨δ, δ0, o⟩ := o
  obtain ⟨δ', δ0', b⟩ := Metric.isOpen_iff.1 oJ s hs
  let r := min δ δ' / 2
  have r0 : 0 < r := by positivity
  have hr : r + r ≤ δ ∧ r + r ≤ δ' := by simp only [r, add_halves]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have ev : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < r ∧ h ≠ 0 := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact (_root_.continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds r0)
  filter_upwards [ev.prod_mk ev] with ⟨h, k⟩ ⟨⟨hh, h0⟩, ⟨hk, k0⟩⟩
  simp only at hh hk h0 k0 ⊢
  set L := deriv (deriv φ) s
  have mem {x : ℝ} (hx : |x| < δ') : HasDerivAt φ (deriv φ (s + x)) (s + x) := by
    have : s + x ∈ J := b (by simpa [Real.dist_eq] using hx)
    exact (h1.differentiableAt (oJ.mem_nhds this)).hasDerivAt
  have key := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => φ (s + h + x) - φ (s + x) - (h * x) • L)
    (f' := fun x => deriv φ (s + h + x) - deriv φ (s + x) - h • L) (C := ε / 2 * |h|) (x := 0) (y := k) (fun x hx => ?_) (fun x hx => ?_)
    (by simpa using r0) (by simpa using hk)
  · have e : (h * k)⁻¹ • (φ (s + h + k) - φ (s + k) - (φ (s + h) - φ s)) - L
        = (h * k)⁻¹ • (φ (s + h + k) - φ (s + k) - (h * k) • L - (φ (s + h + 0) - φ (s + 0) - (h * 0) • L)) := by
      have : L = (h * k)⁻¹ • (h * k) • L := by rw [inv_smul_smul₀ (mul_ne_zero h0 k0)]
      nth_rw 1 [this]
      rw [← smul_sub]; congr 1; simp; ring
    rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul]
    rw [sub_zero, Real.norm_eq_abs] at key
    have p : 0 < |h| * |k| := by positivity
    calc _ ≤ (|h| * |k|)⁻¹ * (ε / 2 * |h| * |k|) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = ε / 2 := by rw [mul_assoc (ε / 2)]; field_simp
      _ < ε := half_lt_self hε
  · have hx : |x| < r := by simpa using hx
    have a1 : HasDerivAt (fun x => φ (s + h + x)) (deriv φ (s + h + x)) x := HasDerivAt.comp_const_add (s + h) x (by
      rw [add_assoc]; exact mem ((abs_add_le _ _).trans_lt ((add_lt_add hh hx).trans_le hr.2)))
    have a2 : HasDerivAt (fun x => φ (s + x)) (deriv φ (s + x)) x := HasDerivAt.comp_const_add s x (mem (by linarith [hr.2]))
    have a3 : HasDerivAt (fun x : ℝ => (h * x) • L) (h • L) x := by simpa using ((hasDerivAt_id x).const_mul h).smul_const L
    exact ((a1.sub a2).sub a3).hasDerivWithinAt
  · have hx : |x| < r := by simpa using hx
    have := @o (s + h + x, s + x) (by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, add_assoc, add_sub_cancel_left]
      exact ⟨(abs_add_le _ _).trans_lt ((add_lt_add hh hx).trans_le hr.1), by linarith [hr.1]⟩)
    simpa [add_sub_add_right_eq_sub] using this

/-- The hypothesis on one family. -/
structure Good (J : Set ℝ) (v : ℝ → H) : Prop where
  dep : Dep J J v v
  smooth : ∀ s ∈ J, ContDiffOn ℝ ∞ (fun t => ⟪v s, v t⟫_ℂ) J

theorem Good.exists_deriv [CompleteSpace H] {J : Set ℝ} (oJ : IsOpen J) {v : ℝ → H} (g : Good J v) {s : ℝ} (hs : s ∈ J) :
    ∃ v', HasDerivAt v v' s := by
  obtain ⟨L, hL⟩ := second_quotient oJ (g.smooth s hs) hs
  let q (h : ℝ) : H := h⁻¹ • (v (s + h) - v s)
  let l : Filter ℝ := 𝓝[≠] 0
  have le : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have D : Tendsto (fun p : ℝ × ℝ => ⟪q p.1, q p.2⟫_ℂ) (l ×ˢ l) (𝓝 L) := by
    refine hL.congr' ?_
    have e1 : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, s + (p.1 + p.2) ∈ J := by
      have : Tendsto (fun p : ℝ × ℝ => p.1 + p.2) (l ×ˢ l) (𝓝 0) := by
        simpa using (tendsto_fst.mono_right le).add (tendsto_snd.mono_right le)
      exact this.eventually (near oJ hs)
    have e2 : ∀ᶠ h in l, s + h ∈ J := (near oJ hs).filter_mono le
    filter_upwards [e1, e2.prod_mk e2] with p m m2
    obtain ⟨h, k⟩ := p
    obtain ⟨mh, mk⟩ := m2
    simp only at m mh mk ⊢
    simp only [q, ← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, Complex.conj_ofReal]
    rw [g.dep _ mh _ hs _ mk _ m (by ring), g.dep _ mh _ hs _ hs _ mh (by ring), add_assoc, smul_eq_mul]
    push_cast; rw [mul_inv]; ring
  have t1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ l) l := tendsto_fst
  have t2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ l) l := tendsto_snd
  have N : Tendsto (fun p : ℝ × ℝ => ‖q p.1 - q p.2‖ ^ 2) (l ×ˢ l) (𝓝 0) := by
    have := (((D.comp (t1.prodMk t1)).sub (D.comp (t1.prodMk t2))).sub ((D.comp (t2.prodMk t1)).sub (D.comp (t2.prodMk t2))))
    have := (Complex.continuous_re.tendsto _).comp this
    simp only [sub_self, Complex.zero_re] at this
    refine this.congr fun p => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
    rfl
  have C : Cauchy (map q l) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp N
  obtain ⟨v', hv⟩ := cauchy_map_iff_exists_tendsto.1 C
  exact ⟨v', hasDerivAt_iff_tendsto_slope_zero.2 hv⟩

theorem Good.next {J : Set ℝ} (oJ : IsOpen J) {v v' : ℝ → H} (g : Good J v) (hv : ∀ s ∈ J, HasDerivAt v (v' s) s) : Good J v' := by
  refine ⟨(g.dep.left oJ hv).right oJ hv, fun s hs => ?_⟩
  have a : ContDiffOn ℝ ∞ (fun t => ⟪v' s, v t⟫_ℂ) J := ((contDiffOn_infty_iff_deriv_of_isOpen oJ).1 (g.smooth s hs)).2.congr fun t ht => by
    rw [(deriv_right (hv t ht) (v s)).deriv, g.dep.swap oJ oJ hv hv hs ht]
  exact ((contDiffOn_infty_iff_deriv_of_isOpen oJ).1 a).2.congr fun t ht => ((deriv_right (hv t ht) (v' s)).deriv).symm

/-- All derivatives in norm. -/
theorem Good.exists_seq [CompleteSpace H] {J : Set ℝ} (oJ : IsOpen J) {v : ℝ → H} (g : Good J v) :
    ∃ V : ℕ → ℝ → H, V 0 = v ∧ ∀ n, ∀ s ∈ J, HasDerivAt (V n) (V (n + 1) s) s := by
  have ex (w : {w : ℝ → H // Good J w}) : ∃ w' : {w : ℝ → H // Good J w}, ∀ s ∈ J, HasDerivAt w.1 (w'.1 s) s := by
    classical
    choose f hf using fun (s : ℝ) (hs : s ∈ J) => w.2.exists_deriv oJ hs
    have h (s) (hs : s ∈ J) : HasDerivAt w.1 ((fun s => if hs : s ∈ J then f s hs else 0) s) s := by
      simp only [dif_pos hs]; exact hf s hs
    exact ⟨⟨_, w.2.next oJ h⟩, h⟩
  choose nx hn using ex
  exact ⟨fun n => (Nat.rec ⟨v, g⟩ (fun _ => nx) n : {w : ℝ → H // Good J w}).1, rfl, fun n => hn _⟩

theorem dep_all {I J : Set ℝ} (oI : IsOpen I) (oJ : IsOpen J) {U V : ℕ → ℝ → H} (hU : ∀ n, ∀ s ∈ I, HasDerivAt (U n) (U (n + 1) s) s)
    (hV : ∀ n, ∀ s ∈ J, HasDerivAt (V n) (V (n + 1) s) s) (d : Dep I J (U 0) (V 0)) (m n : ℕ) : Dep I J (U m) (V n) := by
  induction m with
  | zero => induction n with
    | zero => exact d
    | succ n ih => exact ih.right oJ (hV n)
  | succ m ih => exact ih.left oI (hU m)

end Recon.Jet
