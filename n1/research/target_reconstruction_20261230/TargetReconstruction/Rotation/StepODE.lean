import TargetReconstruction.Rotation.Rate

/-! # Radial Euler derivatives modulo the error bound -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


abbrev R := ℝ → ℂ
abbrev Test := R →ₗ[ℂ] ℂ
def Small (q : ℕ) (f : R) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖f t‖ ≤ C / t^q

variable {q : ℕ} {f g : R}

lemma Small.zero (q : ℕ) : Small q 0 := ⟨0, le_rfl, by simp⟩

lemma Small.add (hf : Small q f) (hg : Small q g) : Small q (f + g) := by
  obtain ⟨A,ha,a⟩ := hf
  obtain ⟨B,hb,b⟩ := hg
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [a,b] with t h k
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add h k)

lemma Small.mul (hf : Small q f) (c : ℂ) : Small q (c • f) := by
  obtain ⟨A,ha,a⟩ := hf
  refine ⟨‖c‖ * A, by positivity, ?_⟩
  filter_upwards [a] with t h
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_div_assoc]
  gcongr

lemma Small.sub (hf : Small q f) (hg : Small q g) : Small q (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

def Euler (q : ℕ) (f g : R) : Prop :=
  ∃ F G : R, (∀ᶠ t in atTop, HasDerivAt F (G t) t) ∧ Small q (f - F) ∧
    Small q (g - fun t : ℝ => (t : ℂ) * G t)

private def relations (q : ℕ) : Submodule ℂ (R × R) where
  carrier := {x | Euler q x.1 x.2}
  zero_mem' := by
    refine ⟨0,0,Eventually.of_forall fun t => hasDerivAt_const t 0, ?_, ?_⟩ <;>
      simpa [Pi.zero_def] using Small.zero q
  add_mem' := by
    rintro ⟨f,g⟩ ⟨u,v⟩ ⟨F,G,d,h,k⟩ ⟨U,V,e,a,b⟩
    refine ⟨F+U,G+V, ?_, ?_, ?_⟩
    · filter_upwards [d,e] with t ht kt using ht.add kt
    · simpa [add_sub_add_comm] using h.add a
    · convert k.add b using 1
      ext1 t
      simp only [Prod.snd_add, Pi.sub_apply, Pi.add_apply]
      ring
  smul_mem' := by
    rintro c ⟨f,g⟩ ⟨F,G,d,h,k⟩
    refine ⟨c • F,c • G, ?_, ?_, ?_⟩
    · filter_upwards [d] with t ht using ht.const_mul c
    · simpa [smul_sub] using h.mul c
    · convert k.mul c using 1
      ext1 t
      change c * g t - t * (c * G t) = c * (g t - t * G t)
      ring

structure Dual (q : ℕ) (P Q : Test) : Prop where
  rel : ∀ f g, Euler q f g → P f = Q g

variable {P Q : Test}

lemma Dual.left (h : Dual q P Q) (hf : Small q f) : P f = 0 := by
  simpa using h.rel f 0 ⟨0,0,Eventually.of_forall fun t => hasDerivAt_const t 0,
    by simpa, by simpa [Pi.zero_def] using Small.zero q⟩

lemma Dual.right (h : Dual q P Q) (hf : Small q f) : Q f = 0 := by
  simpa using (h.rel 0 f ⟨0,0,Eventually.of_forall fun t => hasDerivAt_const t 0,
    by simpa using Small.zero q, by simpa [← Pi.zero_def] using hf⟩).symm

lemma duality (h : ∀ P Q, Dual q P Q → P f = Q g) : Euler q f g := by
  change (f,g) ∈ relations q
  by_contra hn
  obtain ⟨L,ne,le⟩ := Submodule.exists_le_ker_of_notMem hn
  let P := L.comp (LinearMap.inl ℂ R R)
  let Q := -(L.comp (LinearMap.inr ℂ R R))
  have iff (u v : R) : P u = Q v ↔ L (u,v) = 0 := by
    change L (u,0) = -L (0,v) ↔ _
    rw [← add_eq_zero_iff_eq_neg, ← map_add]
    simp
  exact ne ((iff f g).mp (h P Q ⟨fun u v r => (iff u v).mpr (le (show (u,v) ∈ relations q from r))⟩))

private lemma drift (hq : 1 ≤ q) {F G : R} {A : ℝ} (ha : 0 ≤ A)
    (hd : ∀ᶠ t in atTop, HasDerivAt F (G t) t ∧ ‖G t‖ ≤ A / t^(q+1)) :
    ∀ᶠ s in atTop, ∀ t ≥ s, ‖F t - F s‖ ≤ A / s^q := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with s hs hpos
  intro t ht
  let B (x : ℝ) := A / s^q - A / x^q
  have d (x : ℝ) (hx : s ≤ x) : HasDerivAt B (A * q / x^(q+1)) x := by
    have hx' := hpos.trans_le hx
    apply HasDerivAt.congr_deriv (((hasDerivAt_const x A).div (hasDerivAt_pow q x)
      (by positivity)).const_sub (A / s^q))
    rw [pow_succ, show x^q = x^(q-1)*x from by rw [← pow_succ, Nat.sub_add_cancel hq]]
    field_simp
    rw [pow_succ x q, show x^q = x^(q-1)*x from by rw [← pow_succ, Nat.sub_add_cancel hq]]
    ring
  have hF (x : ℝ) (hx : s ≤ x) := (hr x (hs.trans hx)).1.sub_const (F s)
  have e := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (a := s) (b := t) (f := fun x => F x - F s) (f' := G)
    (B := B) (B' := fun x => A * q / x^(q+1))
    (fun x hx => (hF x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hF x hx.1).hasDerivWithinAt)
    (by simp [B]) (fun x hx => (d x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (d x hx.1).hasDerivWithinAt)
    (fun x hx => by
      have hx' := hpos.trans_le hx.1
      apply (hr x (hs.trans hx.1)).2.trans
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right ha (by exact_mod_cast hq)) (by positivity))
    (x := t) ⟨ht,le_rfl⟩
  have := hpos.trans_le ht
  exact e.trans (sub_le_self _ (by positivity))


lemma Small.limit (hq : 1 ≤ q) (hf : Small q f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf
  exact squeeze_zero_norm' h (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop (by omega : q ≠ 0)))

lemma homogeneous (hq : 1 ≤ q) (n : ℕ) (h : Euler q f ((n : ℂ) • f))
    (ht : Tendsto (fun t : ℝ => f t / (t : ℂ)^n) atTop (𝓝 0)) : Small q f := by
  obtain ⟨F,G,d,a,b⟩ := h
  have e := ((a.mul n).sub b)
  obtain ⟨A,ha,he⟩ := e
  let H (t : ℝ) := F t / (t : ℂ)^n
  let J (t : ℝ) := ((t : ℂ) * G t - n * F t) / (t : ℂ)^(n+1)
  have hJ : ∀ᶠ t in atTop, HasDerivAt H (J t) t ∧ ‖J t‖ ≤ A / t^(q+n+1) := by
    filter_upwards [d,he,eventually_gt_atTop 0] with t dt et pt
    constructor
    · have hp := ((hasDerivAt_id' t).ofReal_comp.pow n)
      have nt : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr pt.ne'
      apply HasDerivAt.congr_deriv (dt.div hp (pow_ne_zero _ nt))
      simp only [J, ofReal_one, mul_one, Pi.pow_apply]
      cases n with
      | zero => simp [nt, mul_comm]
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp

    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at et
      rw [show (n : ℂ) * (f t - F t) - (n * f t - t * G t) = (t : ℂ) * G t - n * F t by ring] at et
      rw [show q+n+1 = q+(n+1) by omega, pow_add, ← div_div]
      simp only [J,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos pt]
      gcongr
  have aux : Tendsto (fun t : ℝ => (f - F) t / (t : ℂ)^n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖(f-F) t‖) atTop (𝓝 0) from by simpa using (a.limit hq).norm)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t pt
    rw [norm_div]
    apply div_le_self (by positivity)
    rw [norm_pow, norm_real, Real.norm_eq_abs]
    exact one_le_pow₀ (pt.trans (le_abs_self _))
  have hlim : Tendsto H atTop (𝓝 0) := by
    simpa [H, Pi.sub_apply, ← sub_div] using ht.sub aux
  have hF : Small q F := by
    refine ⟨A,ha,?_⟩
    filter_upwards [drift (q := q+n) (by omega) ha hJ,eventually_gt_atTop 0] with t k pt
    have l := le_of_tendsto ((hlim.sub_const (H t)).norm) (eventually_ge_atTop t |>.mono k)
    simp only [zero_sub,norm_neg,H,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos pt,
      pow_add, ← div_div] at l
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < t^n)).mp l
  simpa using a.add hF

lemma flat (hq : 1 ≤ q) (h : ∀ P Q, Dual q P Q → P f = 0)
    (ht : Tendsto f atTop (𝓝 0)) : Small q f :=
  homogeneous hq 0 (duality fun P Q d => by simpa using h P Q d) (by simpa using ht)

lemma square (hq : 1 ≤ q) (h : ∀ P Q, Dual q P Q → P f - 2 * Q f = 0)
    (ht : Tendsto f atTop (𝓝 0)) : Small q f := by
  apply homogeneous hq 2 (duality fun P Q d => by simpa using sub_eq_zero.mp (h P Q d))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖f t‖) atTop (𝓝 0) from by simpa using ht.norm)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t pt
  rw [norm_div]
  apply div_le_self (by positivity)
  rw [norm_pow, norm_real, Real.norm_eq_abs]
  exact one_le_pow₀ (pt.trans (le_abs_self _))
