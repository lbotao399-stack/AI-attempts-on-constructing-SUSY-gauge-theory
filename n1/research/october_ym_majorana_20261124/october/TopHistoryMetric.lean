-- SPDX-License-Identifier: Apache-2.0
import YM.Next.FREE_KERNELS.Ground

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Lattice Laurent Bloch Precision Next.Free Exterior Matrix
open Work.F06 (sqLength)
open scoped ComplexConjugate

theorem top_history_metric_symbol (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k) (hl : 0 ≤ l)
    {p : Momentum} (hp : p ∈ baseCube) :
    (amend k l (.top j)).read p = (1 + (l : ℂ) • ((symbol 2 p)ᴴ * symbol 2 p))⁻¹ := by
  let R := Train.top j
  let f (_ : Unit) := R
  have hB : Whole (blue k R) := (heart_saves k hk hj f).2.whole ()
  have hX : Whole (drawer k R) := (billed_drawer k hk hj f).whole ()
  have h1 : (blue k R).read p = 1 := ((heart_true k hk hj R).2.echo p hp).trans
    (top_metric k hk j (base_subset_realCube zone_pos hp)).1
  have hx : (drawer k R).read p = symbol 2 p := by
    unfold drawer
    rw [(Whole.boundary 2).read hB hp.1, reading, h1, Matrix.mul_one]
  have hh := ((heated (pledge_warm k l hk hl hj f)).2 ()).1.echo p hp
  change (amend k l R).read p = ((pledge k l R).read p)⁻¹ at hh
  rw [show Train.top j = R from rfl, hh]
  congr 1
  unfold pledge
  rw [hB.read_plus ((hX.flipped.prod hX).weight _) hp.1, read_weight,
    hX.flipped.read hX hp.1, read_opposite _ hp.1, h1, hx]

private theorem mode_norm (n : Side) (p : Site n) (i : Axis) :
    ‖q (mon p) i‖ = 2 * Real.sin (Real.pi * |(lift p i : ℝ)| / (n.val : ℝ)) := by
  have hr : ((mon p i).re : ℂ) = mon p i := by
    apply Complex.ext <;> simp [(physical_iff _).mp (real_frequency p) i]
  have hπ := Real.pi_pos
  have hn := side_pos n
  have hhalf : |(mon p i).re / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    linarith [(mon_mem n p).2 i]
  have he : |(mon p i).re / 2| = Real.pi * |(lift p i : ℝ)| / (n.val : ℝ) := by
    rw [mon_re]
    simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hπ, abs_of_pos hn]
    ring
  change ‖Complex.exp (Complex.I * (mon p i)) - 1‖ = _
  rw [← hr, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.abs_sin_eq_sin_abs_of_abs_le_pi hhalf, he]

theorem grid_maximum_two_form_symbol (n : Side) :
    IsGreatest (Set.range (fun p : Site n => sqLength (q (mon p))))
      (16 * Real.sin (Real.pi * ((n.val / 2 : ℕ) : ℝ) / (n.val : ℝ)) ^ 2) := by
  have hn := side_pos n
  have hπ := Real.pi_pos
  let t := Real.pi * ((n.val / 2 : ℕ) : ℝ) / (n.val : ℝ)
  have hmax : t ≤ Real.pi / 2 := by
    have h : (2 : ℝ) * ((n.val / 2 : ℕ) : ℝ) ≤ (n.val : ℝ) := by
      exact_mod_cast (show 2*(n.val/2) ≤ n.val by omega)
    dsimp [t]
    apply (div_le_iff₀ hn).mpr
    nlinarith [mul_le_mul_of_nonneg_left h hπ.le]
  let y : Cover := fun _ => ((n.val / 2 : ℕ) : ℤ)
  have hy : lift (wrap n y) = y := lift_eq_iff.mpr ⟨rfl, by
    intro i
    have hnz : (0 : ℤ) < (n.val : ℤ) := by exact_mod_cast n.property
    dsimp [y]
    omega⟩
  have total : (∑ _ : Axis, (2 * Real.sin t)^2) = 16 * Real.sin t ^ 2 := by
    simp [Axis]
    ring
  change IsGreatest _ (16 * Real.sin t ^ 2)
  constructor
  · refine ⟨wrap n y, ?_⟩
    dsimp only
    rw [Work.F06.sqLength_apply, ← total]
    apply Finset.sum_congr rfl
    intro i _
    rw [mode_norm, hy]
    change (2 * Real.sin (Real.pi * |(((n.val / 2 : ℕ) : ℤ) : ℝ)| / (n.val : ℝ)))^2 = _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · rintro _ ⟨p, rfl⟩
    dsimp only
    rw [Work.F06.sqLength_apply, ← total]
    apply Finset.sum_le_sum
    intro i _
    have hi := lift_centers p i
    have ha : |(lift p i : ℤ)| ≤ ((n.val / 2 : ℕ) : ℤ) := by
      rw [abs_le]
      omega
    have hb : |(lift p i : ℝ)| ≤ ((n.val / 2 : ℕ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr ha
    have hc : Real.pi * |(lift p i : ℝ)| / (n.val : ℝ) ≤ t := by
      dsimp [t]
      gcongr
    have hz : 0 ≤ Real.pi * |(lift p i : ℝ)| / (n.val : ℝ) := by positivity
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(Real.pi/2) ≤ _) hmax hc
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [mode_norm]
    linarith

theorem one_site_history_metric (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k) (hl : 0 ≤ l)
    (R : Train j) : (amend k l R).acts 1 = 1 := by
  let H := amend k l R
  have hH : Whole H := (insurance k l hk hl hj (fun _ : Unit => R)).1.stock.whole ()
  have hz : (fun p : Site 1 => H.read (mon p)) = fun _ => 1 := by
    funext p
    have hp : p = 0 := by
      have hh : lift p = 0 := by
        funext i
        have h := lift_centers p i
        change -(1 : ℤ) < 2*lift p i ∧ 2*lift p i ≤ 1 at h
        change lift p i = 0
        omega
      calc
        p = wrap 1 (lift p) := (wrap_lift p).symm
        _ = 0 := by rw [hh]; rfl
    rw [hp, mon_zero]
    exact forced_amend k l hk hl hj R
  have hm := circulant 1 H hH.safe
  rw [hz, fiber_one] at hm
  exact Runs.lands hm (Runs.nil _) (rotations_crew 1 _)

theorem two_form_gram_relation (p : Momentum) :
    (symbol 2 p)ᴴ * symbol 2 p + symbol 1 p * (symbol 1 p)ᴴ =
      (sqLength (q p) : ℂ) • 1 := by
  have hs : (∑ i, (star (q p)) i * q p i) = (sqLength (q p) : ℂ) := by
    rw [Work.F06.sqLength_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hg := eq_sub_iff_add_eq.mp (crossed 1 (star (q p)) (q p))
  simpa only [symbol, wedge_adj, hs] using hg

theorem two_form_gram_square (p : Momentum) :
    ((symbol 2 p)ᴴ * symbol 2 p) * ((symbol 2 p)ᴴ * symbol 2 p) =
      (sqLength (q p) : ℂ) • ((symbol 2 p)ᴴ * symbol 2 p) := by
  let X := symbol 2 p
  let Y := symbol 1 p
  have hd : X * Y = 0 := d_d 1 _
  have hg := two_form_gram_relation p
  change Xᴴ * X + Y * Yᴴ = _ at hg
  change (Xᴴ * X) * (Xᴴ * X) = _
  have hxy : (Xᴴ * X) * (Y * Yᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X Y, hd, Matrix.zero_mul, Matrix.mul_zero]
  calc
    _ = (Xᴴ * X) * (Xᴴ * X + Y * Yᴴ) := by rw [Matrix.mul_add, hxy, add_zero]
    _ = _ := by rw [hg, Matrix.mul_smul, Matrix.mul_one]

theorem top_history_metric_closed_symbol (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k)
    (hl : 0 ≤ l) {p : Momentum} (hp : p ∈ baseCube) :
    (amend k l (.top j)).read p = 1 -
      ((l / (1 + l * sqLength (q p)) : ℝ) : ℂ) • ((symbol 2 p)ᴴ * symbol 2 p) := by
  let A := (symbol 2 p)ᴴ * symbol 2 p
  let s := sqLength (q p)
  let a := l / (1 + l * s)
  have hs : A * A = (s : ℂ) • A := two_form_gram_square p
  have hpos : 0 < 1 + l * s := by
    dsimp [s]
    linarith [mul_nonneg hl (Work.F06.sqLength_nonneg (q p))]
  have hid : (a : ℂ) + (l : ℂ) * (a : ℂ) * (s : ℂ) = (l : ℂ) := by
    exact_mod_cast (show a + l*a*s = l by dsimp [a]; field_simp [hpos.ne'])
  rw [top_history_metric_symbol j k l hj hk hl hp]
  apply (inv_eq_left_inv ?_)
  change (1 - (a : ℂ) • A) * (1 + (l : ℂ) • A) = 1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, hs, smul_smul, smul_smul, ← add_smul, hid, add_sub_cancel_right]

private theorem symbol_face_entry (p : Momentum) :
    let T : TypeFace 3 := ⟨{0,1,2}, by decide⟩
    let B : TypeFace 2 := ⟨{0,1}, by decide⟩
    symbol 2 p T B = q p 2 := by
  intro T B
  have h0 : left ℂ 2 0 T B = 0 := by
    rw [left, Matrix.of_apply, dif_pos (by decide), if_neg (by decide)]
  have h1 : left ℂ 2 1 T B = 0 := by
    rw [left, Matrix.of_apply, dif_pos (by decide), if_neg (by decide)]
  have h2 : left ℂ 2 2 T B = 1 := by
    rw [left, Matrix.of_apply, dif_pos (by decide), if_pos (by decide)]
    change (-1 : ℂ)^2 = 1
    norm_num
  have h3 : left ℂ 2 3 T B = 0 := by
    rw [left, Matrix.of_apply, dif_neg (by decide)]
  simp only [symbol, wedge, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ i : Fin 4, _) = _
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ring

theorem top_history_mode_band (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k)
    (hl : 0 ≤ l) {p : Momentum} (hp : p ∈ baseCube) :
    Work.F07.Band ((amend k l (.top j)).read p) (1 + l * sqLength (q p))⁻¹ 1 := by
  intro x
  have he := congr_arg (fun B => Work.F06.pairingRe B x x) (two_form_gram_relation p)
  simp only [Work.F06.pairingRe_add, Work.F06.pairingRe_scale, price_unit,
    Work.F06.pairingRe_gram] at he
  have hh : Work.F06.pairingRe (symbol 1 p * (symbol 1 p)ᴴ) x x =
      sqLength ((symbol 1 p)ᴴ *ᵥ x) := by
    simpa using Work.F06.pairingRe_gram ((symbol 1 p)ᴴ) x
  rw [hh] at he
  change _ ≤ Work.F06.pairingRe _ x x ∧ Work.F06.pairingRe _ x x ≤ _
  rw [top_history_metric_closed_symbol j k l hj hk hl hp, Work.F06.pairingRe_sub,
    Work.F06.pairingRe_scale, price_unit, Work.F06.pairingRe_gram]
  let s := sqLength (q p)
  have hpos : 0 < 1 + l * s := by linarith [mul_nonneg hl (Work.F06.sqLength_nonneg (q p))]
  have hb : sqLength (symbol 2 p *ᵥ x) ≤ s * sqLength x := by
    linarith [Work.F06.sqLength_nonneg ((symbol 1 p)ᴴ *ᵥ x)]
  change (1 + l*s)⁻¹ * sqLength x ≤ sqLength x - l/(1+l*s)*_ ∧
    sqLength x - l/(1+l*s)*_ ≤ 1*sqLength x
  constructor
  · have h' := mul_le_mul_of_nonneg_left hb hl
    field_simp [hpos]
    nlinarith
  · linarith [mul_nonneg (div_nonneg hl hpos.le) (Work.F06.sqLength_nonneg (symbol 2 p *ᵥ x))]

private theorem nonzero_gram_eigenvector {p : Momentum} (hq : q p 2 ≠ 0) :
    ∃ x : TypeFace 2 → ℂ, x ≠ 0 ∧ ((symbol 2 p)ᴴ * symbol 2 p) *ᵥ x = (sqLength (q p) : ℂ) • x := by
  let S := symbol 2 p
  let A := Sᴴ * S
  let B : TypeFace 2 := ⟨{0,1}, by decide⟩
  let T : TypeFace 3 := ⟨{0,1,2}, by decide⟩
  let u (i : TypeFace 2) : ℂ := if B = i then 1 else 0
  have hu : (S *ᵥ u) T = q p 2 := by
    simpa [u, Matrix.mulVec, dotProduct, mul_ite] using symbol_face_entry p
  have hne : A *ᵥ u ≠ 0 := by
    intro hz
    have he : Work.F06.pairingRe A u u = 0 := by simp [Work.F06.pairingRe, hz]
    rw [show A = Sᴴ * S from rfl, Work.F06.pairingRe_gram] at he
    have hc := Work.F06.component_sq_le (S *ᵥ u) T
    rw [hu, he] at hc
    exact (not_lt_of_ge hc) (sq_pos_of_pos (norm_pos_iff.mpr hq))
  refine ⟨A *ᵥ u, hne, ?_⟩
  change A *ᵥ (A *ᵥ u) = _
  rw [Matrix.mulVec_mulVec, show A*A = (sqLength (q p) : ℂ) • A from two_form_gram_square p,
    Matrix.smul_mulVec]

private theorem numeric_of_grid_band {m : Type} [Fintype m] [DecidableEq m] (n : Side)
    {R : Row m m} (hr : Whole R) {v C : ℝ}
    (h : ∀ p : Site n, Work.F07.Band (R.read (mon p)) v C) : Numeric (R.acts n) v C := by
  let L := fun p : Site n => R.read (mon p)
  let K := (n.val : ℝ)^4
  have hK : 0 < K := pow_pos (side_pos n) _
  let F := rotations n m
  have hF : Crew F (K : ℂ) := by
    have hx := rotations_crew n m
    rw [show stageVolume n = (K : ℂ) by unfold stageVolume K; push_cast; rfl] at hx
    exact hx
  intro x
  let x' (i) := (x i : ℂ)
  let y := ((K : ℂ)⁻¹ • Fᴴ) *ᵥ x'
  have hn : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have he : F *ᵥ y = x' := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, hF.2.1, smul_smul, inv_mul_cancel₀ hn,
      one_smul, Matrix.one_mulVec]
  have hg : approached (R.acts n) *ᵥ x' = F *ᵥ (fiber L *ᵥ y) := by
    rw [← he, Matrix.mulVec_mulVec y, Matrix.mulVec_mulVec y,
      show approached (R.acts n)*F = _ from circulant n R hr.safe]
  have h₁ : dotProduct x x = K * sqLength y := by
    have hx : dotProduct x x = (dotProduct (star x') x').re := by simp [x', dotProduct, Complex.re_sum]
    rw [hx, ← he, volume_dot _ _ hF]
    simp [sqLength]
  have h₂ : dotProduct x (R.acts n *ᵥ x) = K * Work.F06.pairingRe (fiber L) y y := by
    have hx : dotProduct x (R.acts n *ᵥ x) = (dotProduct (star x') (approached (R.acts n) *ᵥ x')).re := by
      simp [x', Matrix.mulVec, dotProduct, Complex.re_sum, Finset.mul_sum, approached]
    rw [hx, hg, ← he, volume_dot _ _ hF]
    simp [Work.F06.pairingRe]
  rw [h₁, h₂]
  have hb := bands_ensemble L h y
  change v * sqLength y ≤ Work.F06.pairingRe (fiber L) y y ∧
    Work.F06.pairingRe (fiber L) y y ≤ C * sqLength y at hb
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb.1 hK.le
  · rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hb.2 hK.le

private theorem real_eigenvector_of_mode {m : Type} [Fintype m] [DecidableEq m] (n : Side)
    {R : Row m m} (hr : Whole R) (p : Site n) (e : ℝ) (v : m → ℂ) (hv : v ≠ 0)
    (he : R.read (mon p) *ᵥ v = (e : ℂ) • v) :
    ∃ x : Site n × m → ℝ, x ≠ 0 ∧ R.acts n *ᵥ x = e • x := by
  let z (a : Site n × m) := if a.1 = p then v a.2 else 0
  let F := rotations n m
  let u := F *ᵥ z
  have hz : z ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [z] using congrFun h (p,i)
  have hU : u ≠ 0 := by
    intro h
    have h' := congr_arg (fun x => Fᴴ *ᵥ x) h
    change Fᴴ *ᵥ (F *ᵥ z) = Fᴴ *ᵥ 0 at h'
    rw [Matrix.mulVec_mulVec, (rotations_crew n m).2.2, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h'
    exact hz ((smul_eq_zero.mp h').resolve_left (rotations_crew n m).1)
  have hZ : fiber (fun a : Site n => R.read (mon a)) *ᵥ z = (e : ℂ) • z := by
    funext ⟨a,i⟩
    by_cases ha : a = p
    · subst a
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fiber, z, ite_mul, mul_ite]
        using congrFun he i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fiber, z, ite_mul, mul_ite, ha]
  have hu : approached (R.acts n) *ᵥ u = (e : ℂ) • u := by
    change approached (R.acts n) *ᵥ (F *ᵥ z) = _
    rw [Matrix.mulVec_mulVec, show approached (R.acts n)*F = _ from circulant n R hr.safe,
      ← Matrix.mulVec_mulVec, hZ, Matrix.mulVec_smul]
  have hre : R.acts n *ᵥ (fun i => (u i).re) = e • fun i => (u i).re := by
    funext i
    simpa [Matrix.mulVec, dotProduct, approached, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hu i)
  have him : R.acts n *ᵥ (fun i => (u i).im) = e • fun i => (u i).im := by
    funext i
    simpa [Matrix.mulVec, dotProduct, approached, Complex.im_sum, Complex.mul_im] using
      congrArg Complex.im (congrFun hu i)
  by_cases h : (fun i => (u i).re) = 0
  · refine ⟨_, ?_, him⟩
    intro hm
    apply hU
    funext i
    apply Complex.ext
    · exact congrFun h i
    · exact congrFun hm i
  exact ⟨_, h, hre⟩

theorem top_history_grid_band (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k) (hl : 0 ≤ l)
    (n : Side) : Numeric ((amend k l (.top j)).acts n)
      (1 + l * (16 * Real.sin (Real.pi * ((n.val / 2 : ℕ) : ℝ) / (n.val : ℝ))^2))⁻¹ 1 := by
  have hw := (insurance k l hk hl hj (fun _ : Unit => Train.top j)).1.stock.whole ()
  apply numeric_of_grid_band n hw
  intro p x
  have hs := (grid_maximum_two_form_symbol n).2 (Set.mem_range_self p)
  have hpos : 0 < 1 + l * sqLength (q (mon p)) := by
    linarith [mul_nonneg hl (Work.F06.sqLength_nonneg (q (mon p)))]
  have hx := top_history_mode_band j k l hj hk hl (mon_mem n p) x
  refine ⟨(mul_le_mul_of_nonneg_right ?_ (Work.F06.sqLength_nonneg x)).trans hx.1, hx.2⟩
  apply inv_anti₀ hpos
  gcongr

/-- The lower endpoint is the smallest eigenvalue on the original REAL finite
    torus, with equality attained by a nonzero real two-form, for every side. -/
theorem top_history_attained_metric_floor (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k)
    (hl : 0 ≤ l) (n : Side) :
    let μ := (1 + l * (16 * Real.sin (Real.pi * ((n.val / 2 : ℕ) : ℝ) / (n.val : ℝ))^2))⁻¹
    let H := (amend k l (.top j)).acts n
    Numeric H μ 1 ∧ ∃ x : Body 2 n → ℝ, x ≠ 0 ∧ H *ᵥ x = μ • x := by
  dsimp only
  refine ⟨top_history_grid_band j k l hj hk hl n, ?_⟩
  by_cases hn₁ : n.val = 1
  · have hn : n = 1 := Subtype.ext hn₁
    subst n
    rw [one_site_history_metric j k l hj hk hl]
    let B : TypeFace 2 := ⟨{0,1}, by decide⟩
    let x (a : Body 2 1) : ℝ := if a.2 = B then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · intro h
      have hw := congrFun h ((0 : Site 1), B)
      simp [x] at hw
    · norm_num
  have hn := side_pos n
  have hnz : (0 : ℤ) < (n.val : ℤ) := by exact_mod_cast n.property
  let t := Real.pi * ((n.val / 2 : ℕ) : ℝ) / (n.val : ℝ)
  let b : Site n := wrap n (fun _ => ((n.val / 2 : ℕ) : ℤ))
  have hb : lift b = (fun _ => ((n.val / 2 : ℕ) : ℤ)) := lift_eq_iff.mpr ⟨rfl, by intro i; dsimp; omega⟩
  have hmode (i : Axis) : ‖q (mon b) i‖ = 2 * Real.sin t := by
    rw [mode_norm, hb]
    change 2 * Real.sin (Real.pi * |(((n.val / 2 : ℕ) : ℤ) : ℝ)| / (n.val : ℝ)) = _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsq : sqLength (q (mon b)) = 16 * Real.sin t^2 := by
    rw [Work.F06.sqLength_apply]
    simp only [hmode, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Axis]
    ring
  have ht : 0 < t := by
    have hm : 0 < n.val / 2 := by have := n.property; omega
    dsimp [t]
    positivity
  have htπ : t < Real.pi := by
    have hm : ((n.val / 2 : ℕ) : ℝ) < (n.val : ℝ) := by
      exact_mod_cast Nat.div_lt_self n.property (by decide : 1 < 2)
    exact (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hm Real.pi_pos)
  have hq : q (mon b) 2 ≠ 0 := norm_pos_iff.mp ((hmode 2).symm ▸
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht htπ))
  obtain ⟨x, hx, hA⟩ := nonzero_gram_eigenvector hq
  have hw : Whole (amend k l (.top j)) := (insurance k l hk hl hj (fun _ : Unit => Train.top j)).1.stock.whole ()
  apply real_eigenvector_of_mode n hw b _ x hx
  let s := sqLength (q (mon b))
  have hd : 0 < 1+l*s := by linarith [mul_nonneg hl (Work.F06.sqLength_nonneg (q (mon b)))]
  calc
    _ = x - ((l/(1+l*s) : ℝ) : ℂ) • ((s : ℂ) • x) := by
      rw [top_history_metric_closed_symbol j k l hj hk hl (mon_mem n b),
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hA]
    _ = ((1 : ℂ) - ((l/(1+l*s) : ℝ) : ℂ) * (s : ℂ)) • x := by
      rw [sub_smul, one_smul, smul_smul]
    _ = _ := by
      change _ = (((1+l*(16*Real.sin t^2))⁻¹ : ℝ) : ℂ) • x
      rw [← hsq]
      congr 1
      exact_mod_cast (show 1 - l/(1+l*s)*s = (1+l*s)⁻¹ by field_simp [hd.ne']; ring)

end YM.OctoberReview

#print axioms YM.OctoberReview.top_history_metric_symbol
#print axioms YM.OctoberReview.grid_maximum_two_form_symbol
#print axioms YM.OctoberReview.one_site_history_metric
#print axioms YM.OctoberReview.two_form_gram_relation
#print axioms YM.OctoberReview.two_form_gram_square
#print axioms YM.OctoberReview.top_history_metric_closed_symbol
#print axioms YM.OctoberReview.top_history_mode_band
#print axioms YM.OctoberReview.top_history_grid_band
#print axioms YM.OctoberReview.top_history_attained_metric_floor
