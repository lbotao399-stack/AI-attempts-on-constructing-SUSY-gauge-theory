import LatticeDag.Split.Fields.Refl1

/-!
# Reflection positivity for products of centered fields
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} {θ : Fin 4 → Label → Label}

/-! ## Algebra -/

theorem cent_mem {C : Submodule ℂ FA} (c : FA → ℂ) (xs : List FA) : ∀ u : FA, (∀ s : List FA, s.Sublist xs → u * s.prod ∈ C) →
    u * (xs.map fun x => x - c x • 1).prod ∈ C := by
  induction xs with
  | nil => intro u h; simpa using h [] (List.Sublist.refl _)
  | cons x t ih =>
    intro u h
    have h1 := ih (u * x) fun s hs => by simpa [mul_assoc] using h (x :: s) (hs.cons₂ x)
    have h2 := ih u fun s hs => h s (hs.cons x)
    have e : ∀ T : FA, u * ((x - c x • 1) * T) = u * x * T - c x • (u * T) := fun T => by
      rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    rw [List.map_cons, List.prod_cons, e]
    exact C.sub_mem h1 (C.smul_mem _ h2)

theorem dag_list (xs : List FA) : dag θ xs.prod = (xs.map (dag θ)).reverse.prod := by
  induction xs with
  | nil => simp [dag_one]
  | cons x t ih => simp [dag_mul, ih]

theorem dag_cent {l : FA →ₗ[ℂ] ℂ} {xs : List FA} (h : ∀ x ∈ xs, l (dag θ x) = conj (l x)) :
    dag θ (cent l xs) = cent l (xs.map (dag θ)).reverse := by
  rw [cent, dag_list, cent, List.map_map, List.map_reverse, List.map_map]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  simp only [comp, dag_sub, dag_smul, dag_one, h x hx]

theorem cent_append (l : FA →ₗ[ℂ] ℂ) (xs ys : List FA) : cent l (xs ++ ys) = cent l xs * cent l ys := by simp [cent]

/-- A positive form is hermitian. -/
theorem herm {l : FA →ₗ[ℂ] ℂ} {C : Submodule ℂ FA} (h : ∀ a ∈ C, 0 ≤ (l (dag θ a * a)).re ∧ (l (dag θ a * a)).im = 0) {a b : FA} (ha : a ∈ C) (hb : b ∈ C) :
    l (dag θ b * a) = conj (l (dag θ a * b)) := by
  have h1 := (h _ (C.add_mem ha hb)).2
  have h2 := (h _ (C.add_mem ha (C.smul_mem Complex.I hb))).2
  have ea := (h a ha).2
  have eb := (h b hb).2
  simp only [dag_add, dag_smul, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.conj_I, Complex.add_im,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, ea, eb, Complex.mul_re] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

theorem lim_nonneg {𝒰 : Filter ℕ} [𝒰.NeBot] {x : ℕ → ℂ} {S : ℂ} (hx : Tendsto x 𝒰 (𝓝 S)) (h : ∀ η : ℝ, 0 < η → ∀ᶠ N in 𝒰, ∃ t : ℝ, 0 ≤ t ∧ ‖x N - t‖ ≤ η) :
    0 ≤ S.re ∧ S.im = 0 := by
  have hre : ∀ η : ℝ, 0 < η → -η ≤ S.re ∧ |S.im| ≤ η := fun η hη => by
    refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hx) ?_, le_of_tendsto ((continuous_abs.comp Complex.continuous_im).tendsto _ |>.comp hx) ?_⟩
    · filter_upwards [h η hη] with N ⟨t, ht, hN⟩
      have := (Complex.abs_re_le_norm _).trans hN
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
      simp only [comp]; linarith [this.1]
    · filter_upwards [h η hη] with N ⟨t, ht, hN⟩
      have := (Complex.abs_im_le_norm _).trans hN
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact this
  exact ⟨le_of_forall_pos_le_add fun η hη => by linarith [(hre η hη).1],
    abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by simpa using (hre η hη).2)⟩

/-! ## Words in one half -/

/-- Tests at times at least `ε`. -/
structure Half (k : ℕ) (ρ ε : ℝ) (fs : List Test) : Prop where
  tw : TW k ρ ε fs
  pos : ∀ f ∈ fs, ∀ x ∈ tsupport f, ε ≤ x 0

def HW (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ) : Set Word := {w | GW 𝓥 k ρ ε w ∧ ∀ p ∈ w, ∀ x ∈ tsupport p.2, ε ≤ x 0}

theorem Half.hw {𝓥 : Finset Label} {k : ℕ} {ρ ε : ℝ} {fs gs : List Test} (h : Half k ρ ε fs) (s : gs.Sublist fs) : Choice 𝓥 gs ⊆ HW 𝓥 k ρ ε := by
  intro w hw
  refine ⟨(h.tw.sublist s).gw hw, fun p hp => h.pos _ (s.subset ?_)⟩
  rw [← hw.1]; exact List.mem_map_of_mem hp

/-- The reflected tests and further tests in the same half. -/
theorem Half.join {k : ℕ} {ρ ε : ℝ} (hε : 0 < ε) {fs gs : List Test} (h : Half k ρ ε fs) (h' : Half k ρ ε gs) :
    TW (2 * k) ρ ε ((fs.map (reflT 0)).reverse ++ gs) where
  len := by have := h.tw.len; have := h'.tw.len; simp; omega
  supp f hf x hx := by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hf)
      have := h.tw.supp g hg (reflT_supp hx)
      rw [mem_closedBall_zero_iff] at this ⊢
      rwa [LinearIsometryEquiv.norm_map] at this
    · exact h'.tw.supp f hf hx
  sep := by
    rw [List.pairwise_append]
    refine ⟨?_, h'.tw.sep, fun f hf g hg x hx y hy => ?_⟩
    · rw [List.pairwise_reverse, List.pairwise_map]
      refine h.tw.sep.imp fun {f g} hfg x hx y hy => ?_
      have := hfg _ (reflT_supp hy) _ (reflT_supp hx)
      rwa [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev] at this
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hf)
      have h1 := h.pos f' hf' _ (reflT_supp hx)
      have h2 := h'.pos g hg _ hy
      rw [BoundsSplit.flip_apply, if_pos rfl] at h1
      refine le_trans ?_ (PiLp.norm_apply_le (x - y) 0)
      rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]; right; linarith

theorem gw_reflW {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {k : ℕ} {ρ ε : ℝ} (hε : 0 < ε) {u v : Word} (hu : u ∈ HW 𝓥 k ρ ε) (hv : v ∈ HW 𝓥 k ρ ε) :
    GW 𝓥 (2 * k) ρ ε (reflW D.θ 0 u ++ v) := by
  have half : ∀ {w}, w ∈ HW 𝓥 k ρ ε → Half k ρ ε (w.map Prod.snd) := fun {w} hw =>
    ⟨⟨by simpa using hw.1.len, fun f hf => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf; exact hw.1.supp p hp,
      by rw [List.pairwise_map]; exact hw.1.sep⟩, fun f hf => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf; exact hw.2 p hp⟩
  refine ((half hu).join hε (half hv)).gw (𝓥 := 𝓥) ⟨?_, fun p hp => ?_⟩
  · simp [reflW, List.map_reverse, Function.comp_def, reflM]
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      exact h𝓥.refl 0 _ (hu.1.label q hq)
    · exact hv.1.label p hp

/-- The part of `ReflectionPositive` for one period. -/
def RP (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → Word),
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧ (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧
      (w s).Pairwise (Sep δ)) →
    ∀ (c : Fin n → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' * wordVal D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η

theorem pos_span {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {k i : ℕ} {ρ ε : ℝ} (hε : 0 < ε) (hi : RP D i) (hρ : ρ ≤ tr.side i / 2 - ε)
    (hb : ∀ w, GW 𝓥 (2 * k) ρ ε w → ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {a : FA} (ha : a ∈ spanW (HW 𝓥 k ρ ε)) : 0 ≤ (L D i 𝒰 (dag D.θ a * a)).re ∧ (L D i 𝒰 (dag D.θ a * a)).im = 0 := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 ha
  choose w hw hg using fun s => (g s).2
  have e : dag D.θ (∑ s, c s • (g s : FA)) * ∑ s, c s • (g s : FA) =
      ∑ s, ∑ s', (star (c s) * c s') • mon (reflW D.θ 0 (w s) ++ w s') := by
    rw [dag_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← hg s, ← hg s', dag_smul, dag_mon, smul_mul_smul_comm, ← mon_append]; rfl
  rw [e]
  refine lim_nonneg (𝒰 := (𝒰 : Filter ℕ)) (x := fun N => Wv D.R D.z i N (∑ s, ∑ s', (star (c s) * c s') • mon (reflW D.θ 0 (w s) ++ w s')))
    (L_lim (𝒢 := {w | GW 𝓥 (2 * k) ρ ε w}) hb h𝒰 ?_) fun η hη => ?_
  · exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, gw_reflW h𝓥 hε (hw s) (hw s'), rfl⟩)
  · refine h𝒰 ((hi 0 ε hε n w (fun s => ⟨fun p hp => h𝓥.gen _ ((hw s).1.label p hp), fun p hp x hx μ => ?_, (hw s).2, (hw s).1.sep⟩) c η hη).mono fun N hN => ?_)
    · have := mem_closedBall_zero_iff.1 ((hw s).1.supp p hp hx)
      have h2 := PiLp.norm_apply_le x μ
      rw [Real.norm_eq_abs] at h2
      linarith
    · simpa only [map_sum, map_smul, Wv_mon, smul_eq_mul] using hN

/-! ## Labels as combinations of the generating labels -/

theorem exists_rep (hC : Conventions D) (V : Label) : ∃ c : Label →₀ ℂ, (∀ v ∈ c.support, v ∈ D.G) ∧ ∑ v ∈ c.support, c v • v = V := by
  have : V ∈ Submodule.span ℂ D.G := by rw [hC.span]; trivial
  obtain ⟨c, h1, h2⟩ := (Submodule.mem_span_set).1 this
  exact ⟨c, fun v hv => h1 hv, h2⟩

variable (hC : Conventions D)

def rep (V : Label) : Label →₀ ℂ := (exists_rep hC V).choose
theorem rep_gen (V : Label) : ∀ v ∈ (rep hC V).support, v ∈ D.G := (exists_rep hC V).choose_spec.1
theorem rep_sum (V : Label) : ∑ v ∈ (rep hC V).support, rep hC V v • v = V := (exists_rep hC V).choose_spec.2

/-- The reflection of any label: the antilinear extension of `D.θ 0`. -/
def tL (V : Label) : Label := ∑ v ∈ (rep hC V).support, conj (rep hC V v) • D.θ 0 v

/-- The reflection of a field. -/
def tM (p : Mark) : Mark := (tL hC p.1, reflT 0 p.2)

/-- The field as a combination of generating fields, up to a constant. -/
def el (p : Mark) : FA := lin (rep hC p.1).support (rep hC p.1) id p.2

theorem el_rep {tr' : Trajectory} (R' : Renormalization tr') (z' : ℕ → ℕ → Label → Test → ℂ) {𝓥 : Finset Label} {l : Word} (h : ∀ p ∈ l, (rep hC p.1).support ⊆ 𝓥) :
    Split.Rep R' z' 𝓥 (l.map fun p => (el hC p, p)) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  refine ⟨lin_single _ _ fun v hv => h p hp hv, fun i N => ⟨∑ v ∈ (rep hC p.1).support, rep hC p.1 v * z' i N v p.2, ?_⟩⟩
  rw [el, act_lin]
  simp only [id, rep_sum]

theorem dag_rep {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {l : Word} (h : ∀ p ∈ l, (rep hC p.1).support ⊆ 𝓥) :
    Split.Rep D.R D.z 𝓥 (l.map fun p => (dag D.θ (el hC p), tM hC p)) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  dsimp only
  rw [el, dag_lin]
  exact ⟨lin_single _ _ fun v hv => h𝓥.refl 0 _ (h p hp hv), fun i N => ⟨_, act_lin _ _ _ _ _ _ _ _⟩⟩

/-- The limit of the correlation function of a reflected word and a word. -/
theorem gram_lim {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {k i : ℕ} {ρ ε : ℝ} (hε : 0 < ε) (hi : RP D i) (hρ : ρ ≤ tr.side i / 2 - ε)
    (hb : ∀ w, GW 𝓥 (2 * k) ρ ε w → ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {l : Word} (hl : ∀ p ∈ l, (rep hC p.1).support ⊆ 𝓥) (hf : Half k ρ ε (l.map Prod.snd)) :
    cent (L D i 𝒰) (l.map (el hC)) ∈ spanW (HW 𝓥 k ρ ε) ∧
    ∀ l' : Word, (∀ p ∈ l', (rep hC p.1).support ⊆ 𝓥) → Half k ρ ε (l'.map Prod.snd) →
    Tendsto (fun N => corrA D.R i N ((l.map (tM hC)).reverse ++ l')) 𝒰
      (𝓝 (L D i 𝒰 (dag D.θ (cent (L D i 𝒰) (l.map (el hC))) * cent (L D i 𝒰) (l'.map (el hC))))) := by
  have sub : ∀ s : List FA, s.Sublist (l.map (el hC)) → s.prod ∈ spanW (HW 𝓥 k ρ ε) := fun s hs => by
    refine (el_rep hC D.R D.z hl).mem (fun gs hg => hf.hw (by simpa [Function.comp_def] using hg)) (by simpa [Function.comp_def] using hs)
  have pos := fun a (ha : a ∈ spanW (HW 𝓥 k ρ ε)) => pos_span h𝓥 hε hi hρ hb h𝒰 ha
  have one : (1 : FA) ∈ spanW (HW 𝓥 k ρ ε) := by simpa using sub [] (List.nil_sublist _)
  refine ⟨by simpa [cent] using cent_mem (L D i 𝒰) (l.map (el hC)) 1 fun s hs => by simpa using sub s hs, fun l' hl' hf' => ?_⟩
  rw [dag_cent, ← cent_append]
  · have rep2 : Split.Rep D.R D.z 𝓥 ((l.map fun p => (dag D.θ (el hC p), tM hC p)).reverse ++ l'.map fun p => (el hC p, p)) := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact dag_rep hC h𝓥 hl q (List.mem_reverse.1 hq)
      · exact el_rep hC D.R D.z hl' q hq
    have := corr_lim D.R D.z (l := L D i 𝒰) rep2 (𝒢 := {w | GW 𝓥 (2 * k) ρ ε w}) (fun gs hg w hw => ((hf.join hε hf').sublist ?_).gw hw)
      fun a ha => L_lim hb h𝒰 ha
    · simpa [List.map_reverse, Function.comp_def] using this
    · simpa [List.map_reverse, Function.comp_def, tM] using hg
  · intro x hx
    have hx' : x ∈ spanW (HW 𝓥 k ρ ε) := by simpa using sub [x] (List.singleton_sublist.2 hx)
    simpa [dag_one] using herm pos one hx'

end LatticeDag.Split
