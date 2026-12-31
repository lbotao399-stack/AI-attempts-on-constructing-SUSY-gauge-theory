import Recon.Proof.PieceLawsSpace

/-! # The node `PieceLaws`, second part: the laws with time translations and boosts

`T` and `B` are continuations of motions of words. If a unitary operator moves words and its motion commutes with these motions, both sides of the law
are holomorphic in a strip and agree at small imaginary parameters (`commute`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace PieceLaw


open Near

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} {A B : SL2} {K : Space S o}

/-! ## The general law -/

theorem flow_zero (U : Flow K.H) (v : K.H) : U.u 0 v = v := (U.u 0).injective (by rw [← U.add, add_zero])

/-- The flow `U` continues the motions `W s` of words. -/
structure Continues (K : Space S o) (U : Flow K.H) (W : ℝ → Wd Label → Wd Label) : Prop where
  zero : ∀ F, W 0 F = F
  strip : ∀ F, Positive F → ∃ δ > (0 : ℝ), (∀ t, |t| < δ → Positive (W t F)) ∧
    DifferentiableOn ℂ (fun z : ℂ => U.u z.re (K.cls (W z.im F))) {z | |z.im| < δ}

/-- An operator that moves words by `m` commutes with the flow, up to the sign `ε` of the parameter, if the motions of words do. -/
theorem commute {U : Flow K.H} {W : ℝ → Wd Label → Wd Label} (c : Continues K U W) (V : K.H ≃ₗᵢ[ℂ] K.H) (m : Wd Label → Wd Label)
    (hm : ∀ F, Positive F → Positive (m F) ∧ V (K.cls F) = K.cls (m F)) (ε : ℝ) (hε : |ε| = 1)
    (h : ∀ s F, m (W s F) = W (ε * s) (m F)) (t : ℝ) (v : K.H) :
    V (U.u t v) = U.u (ε * t) (V v) := by
  refine ext_words K ((U.u t).trans V) (V.trans (U.u (ε * t))) (fun F pF => ?_) v
  change V (U.u t _) = U.u (ε * t) (V _)
  obtain ⟨δ, δ0, pos, d⟩ := c.strip F pF
  obtain ⟨δ', δ0', -, d'⟩ := c.strip (m F) (hm F pF).1
  have re (z : ℂ) : ((ε : ℂ) * z).re = ε * z.re := by simp
  have im (z : ℂ) : ((ε : ℂ) * z).im = ε * z.im := by simp
  have a := V.toContinuousLinearEquiv.differentiable.comp_differentiableOn d
  have b : DifferentiableOn ℂ (fun z : ℂ => U.u (ε * z.re) (K.cls (W (ε * z.im) (m F)))) {z | |z.im| < δ'} := by
    have := d'.comp (f := fun z : ℂ => (ε : ℂ) * z) (s := {z | |z.im| < δ'}) (by fun_prop) fun z (hz : |z.im| < δ') => by
      change |((ε : ℂ) * z).im| < δ'
      rwa [im, abs_mul, hε, one_mul]
    simpa only [Function.comp_def, re, im] using this
  refine ext_inner_left ℂ fun y => ?_
  have := strip_eq (lt_min δ0 δ0') (f := fun z => ⟪y, V (U.u z.re (K.cls (W z.im F)))⟫_ℂ)
    (g := fun z => ⟪y, U.u (ε * z.re) (K.cls (W (ε * z.im) (m F)))⟫_ℂ)
    (((innerSL ℂ y).differentiable.comp_differentiableOn a).mono fun z (hz : |z.im| < _) => lt_of_lt_of_le hz (min_le_left _ _))
    (((innerSL ℂ y).differentiable.comp_differentiableOn b).mono fun z (hz : |z.im| < _) => lt_of_lt_of_le hz (min_le_right _ _))
    (fun s hs => by
      have r : ((s : ℂ) * I).re = 0 := by simp
      have i : ((s : ℂ) * I).im = s := by simp
      simp only [r, i, mul_zero, flow_zero]
      rw [(hm _ (pos s (hs.trans_le (min_le_left _ _)))).2, h]) t
  simpa only [ofReal_re, ofReal_im, mul_zero, c.zero, (hm F pF).2] using this

/-! ## The motions of time and the boosts -/

/-- The Euclidean rotation in the plane `(x₀, x₃)`. It is diagonal, so both matrices of the pair are the same. -/
def Ct (t : ℝ) : SL2 := ⟨boost 2 (t * I), boost_det 2 _⟩

theorem un_Ct (t : ℝ) : Un (Ct t) := boost_unitary 2 t

theorem Ct_exp (t : ℝ) : (Ct t).1 = !![Complex.exp (t * I / 2), 0; 0, Complex.exp (-(t * I / 2))] := by
  change boost 2 _ = _
  rw [Plane.boost2, Complex.cosh_add_sinh, Complex.cosh_sub_sinh]

theorem Ct_sym (t : ℝ) : (Ct t).1ᵀ = (Ct t).1 := by
  rw [Ct_exp]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem Ct_zero : Ct 0 = 1 := Subtype.ext (by
  rw [Ct_exp]; ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem Ct_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Ct p.1).1 i j := by
  have c : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * I / 2 := ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).div_const _
  have a := (Complex.contDiff_exp (𝕜 := ℝ)).comp c
  have b := (Complex.contDiff_exp (𝕜 := ℝ)).comp c.neg
  simp only [Ct_exp]
  fin_cases i <;> fin_cases j
  · exact a
  · exact contDiff_const
  · exact contDiff_const
  · exact b

/-- Small motions keep a positive word positive. -/
theorem near (hS : OrbitSmooth Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) {A : ℝ → SL2} {y : ℝ → E4} {W : ℝ → Wd Label}
    (sA : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (A p.1).1 i j) (sy : ContDiff ℝ ∞ y) (u : ∀ t, Un (A t)) (W0 : W 0 = F)
    (h : ∀ t, Rigid o (A t) (A t) (y t) F (W t)) : ∃ δ > (0 : ℝ), ∀ t, |t| < δ → Positive (W t) := by
  have := (hS S G o ax K (fun p => A p.1) (fun p => A p.1) (fun p => y p.1) sA sA (sy.comp contDiff_fst) (fun p => ⟨u _, u _⟩) F (fun p => W p.1) pF
    (fun p => h p.1) (0, 0) (by change Positive (W 0); rw [W0]; exact pF)).1
  have ev : ∀ᶠ t : ℝ in 𝓝 0, Positive (W t) :=
    ((Continuous.prodMk continuous_id continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), (0 : ℝ)) rfl).eventually this
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨δ, δ0, fun t ht => hδ (by simpa using ht)⟩

theorem strip_reach {W : ℝ → Wd Label} {δ : ℝ} (h : ∀ t, |t| < δ → Positive (W t)) : {z : ℂ | |z.im| < δ} ⊆ {z | z.im ∈ reach W} :=
  fun _ hz s hs => h s (lt_of_le_of_lt (by simpa using Set.abs_sub_left_of_mem_uIcc hs) hz)

theorem time_continues (hS : OrbitSmooth Label) (ax : Axioms S G o) (P : Pieces K) : Continues K P.T fun s F => shw (s • e0) F := by
  have z (F : Wd Label) : shw ((0 : ℝ) • e0) F = F := by rw [zero_smul, shw_zero]
  refine ⟨z, fun F pF => ?_⟩
  obtain ⟨δ, δ0, pos⟩ := near hS ax K pF (A := fun _ => 1) (y := fun t => t • e0) (W := fun t => shw (t • e0) F) (fun _ _ => contDiff_const)
    (contDiff_id.smul contDiff_const) (fun _ => un_one) (z F) fun t => by
      beta_reduce
      rw [Rigid, shw, List.forall₂_map_right_iff]
      refine (turned_one (o := o) F).imp fun a b h => ⟨h.1, fun x x' e => ?_⟩
      change b.2 (x' + t • e0 - t • e0) = _
      rw [add_sub_cancel_right]; exact h.2 x x' e
  exact ⟨δ, δ0, pos, (P.time F (fun t => shw (t • e0) F) pF fun t => shw_moved _ _).mono (strip_reach pos)⟩

theorem boost_continues (hS : OrbitSmooth Label) (ax : Axioms S G o) (P : Pieces K) : Continues K P.B fun s F => tw o (Ct s) (Ct s) F := by
  have z (F : Wd Label) : tw o (Ct 0) (Ct 0) F = F := by rw [Ct_zero, tw_one]
  have t (F s) : Turned o (Ct s) (Ct s) F (tw o (Ct s) (Ct s) F) := tw_turned (un_Ct s) (un_Ct s) F
  refine ⟨z, fun F pF => ?_⟩
  obtain ⟨δ, δ0, pos⟩ := near hS ax K pF (A := Ct) (y := fun _ => 0) (W := fun s => tw o (Ct s) (Ct s) F) Ct_smooth contDiff_const un_Ct (z F)
    fun s => (t F s).imp fun a b h => ⟨h.1, fun x x' e => by rw [add_zero]; exact h.2 x x' e⟩
  exact ⟨δ, δ0, pos, (P.boosts Ct Ct F _ (fun s => ⟨rfl, (Ct_sym s).symm⟩) pF (t F)).mono (strip_reach pos)⟩

/-! ## The laws -/

variable (hS : OrbitSmooth Label) (ax : Axioms S G o) (P : Pieces K)

theorem rot_moves (hA : Un A) (F : Wd Label) (pF : Positive F) : Positive (tw o A (cj A) F) ∧ P.R A (K.cls F) = K.cls (tw o A (cj A) F) :=
  ⟨tw_positive hA pF, rot_word P hA pF⟩

theorem space_moves (y : Fin 3 → ℝ) (F : Wd Label) (pF : Positive F) : Positive (shw (sp y) F) ∧ P.Y y (K.cls F) = K.cls (shw (sp y) F) :=
  ⟨shw_positive y pF, space_word P y pF⟩

include hS ax

theorem T_Y (t : ℝ) (y : Fin 3 → ℝ) (v : K.H) : P.T.u t (P.Y y v) = P.Y y (P.T.u t v) := by
  have := commute (time_continues hS ax P) (P.Y y) _ (space_moves P y) 1 abs_one (fun s F => by
    rw [one_mul, shw_shw, shw_shw, add_comm]) t v
  rw [this, one_mul]

theorem R_T (hA : Un A) (t : ℝ) (v : K.H) : P.R A (P.T.u t v) = P.T.u t (P.R A v) := by
  have e (s : ℝ) : euc (s • e0) = (s : ℂ) • (1 : M2) := by
    rw [Plane.euc_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp [e0]
  have := commute (time_continues hS ax P) (P.R A) _ (rot_moves P hA) 1 abs_one (fun s F => by
    rw [one_mul, tw_shw hA (un_cj hA) (y' := s • e0)]
    rw [e, cj_transpose, Matrix.mul_smul, mul_one, Matrix.smul_mul, show A.1 * A.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hA]) t v
  rw [this, one_mul]

theorem B_Y (y : Fin 3 → ℝ) (y2 : y 2 = 0) (t : ℝ) (v : K.H) : P.B.u t (P.Y y v) = P.Y y (P.B.u t v) := by
  have := commute (boost_continues hS ax P) (P.Y y) _ (space_moves P y) 1 abs_one (fun s F => by
    rw [one_mul, tw_shw (un_Ct s) (un_Ct s) (y' := sp y)]
    have y3 : sp y 3 = 0 := y2
    have y0 : sp y 0 = 0 := rfl
    have p : Complex.exp (s * I / 2) * Complex.exp (-(s * I / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Ct_sym, Ct_exp, Plane.euc_entries, y3, y0, Matrix.mul_fin_two, Matrix.mul_fin_two]
    generalize Complex.exp (s * I / 2) = a at *
    generalize Complex.exp (-(s * I / 2)) = b at *
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination (I * (sp y 1 : ℂ) + sp y 2) * p
    · linear_combination (I * (sp y 1 : ℂ) - sp y 2) * p) t v
  rw [this, one_mul]

/-- A rotation of space that commutes with the rotations in the plane `(x₀, x₃)`, up to a sign of the angle. -/
theorem R_B (hA : Un A) (ε : ℝ) (hε : |ε| = 1) (h : ∀ s, A * Ct s = Ct (ε * s) * A) (h' : ∀ s, cj A * Ct s = Ct (ε * s) * cj A) (t : ℝ) (v : K.H) :
    P.R A (P.B.u t v) = P.B.u (ε * t) (P.R A v) :=
  commute (boost_continues hS ax P) (P.R A) _ (rot_moves P hA) ε hε (fun s F => by
    rw [tw_mul (un_Ct _) (un_Ct _) hA (un_cj hA), tw_mul hA (un_cj hA) (un_Ct _) (un_Ct _), h, h']) t v

omit hS ax in
/-- The entries of a product with a diagonal matrix. -/
theorem aa_entries {t s : ℝ} (h : A * aa t = aa s * A) (i j : Fin 2) :
    A.1 i j * (if j = 0 then (Real.exp (t / 2) : ℂ) else Real.exp (-(t / 2))) =
      (if i = 0 then (Real.exp (s / 2) : ℂ) else Real.exp (-(s / 2))) * A.1 i j := by
  have := congrFun (congrFun (congrArg Subtype.val h) i) j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply] at this
  fin_cases i <;> fin_cases j <;> simpa [aa, Fin.sum_univ_two, -Complex.ofReal_exp] using this

omit hS ax in
theorem zero_of_exp {x : ℂ} {a b : ℝ} (ab : a ≠ b) (h : x * Real.exp a = Real.exp b * x) : x = 0 := by
  have : x * ((Real.exp a : ℂ) - Real.exp b) = 0 := by linear_combination h
  refine (mul_eq_zero.mp this).resolve_right fun e => ab ?_
  exact Real.exp_injective (by exact_mod_cast sub_eq_zero.mp e)

omit hS ax in
/-- A diagonal matrix commutes with the rotations in the plane `(x₀, x₃)`. -/
theorem diag_Ct (h1 : A.1 0 1 = 0) (h2 : A.1 1 0 = 0) (s : ℝ) : A * Ct s = Ct s * A := Subtype.ext (by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Ct_exp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_comm])

omit hS ax in
/-- An off-diagonal matrix inverts them. -/
theorem weyl_Ct (h1 : A.1 0 0 = 0) (h2 : A.1 1 1 = 0) (s : ℝ) : A * Ct s = Ct (-s) * A := Subtype.ext (by
  have n : ((-s : ℝ) : ℂ) * I / 2 = -(s * I / 2) := by push_cast; ring
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Ct_exp, Ct_exp, n, neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_comm])

omit hS ax in
theorem cj_entry {i j : Fin 2} (h : A.1 i j = 0) : (cj A).1 i j = 0 := by
  change conj (A.1 i j) = 0
  rw [h, map_zero]

theorem R_diag (hA : Un A) (h : ∀ t, A * aa t = aa t * A) (t : ℝ) (v : K.H) : P.R A (P.B.u t v) = P.B.u t (P.R A v) := by
  have h1 : A.1 0 1 = 0 := zero_of_exp (a := -(1 / 2)) (b := 1 / 2) (by norm_num) (by simpa using aa_entries (h 1) 0 1)
  have h2 : A.1 1 0 = 0 := zero_of_exp (a := 1 / 2) (b := -(1 / 2)) (by norm_num) (by simpa using aa_entries (h 1) 1 0)
  have := R_B hS ax P hA 1 abs_one (fun s => by rw [one_mul]; exact diag_Ct h1 h2 s)
    (fun s => by rw [one_mul]; exact diag_Ct (cj_entry h1) (cj_entry h2) s) t v
  rwa [one_mul] at this

theorem R_weyl (hA : Un A) (h : ∀ t, A * aa t = aa (-t) * A) (t : ℝ) (v : K.H) : P.R A (P.B.u t v) = P.B.u (-t) (P.R A v) := by
  have h1 : A.1 0 0 = 0 := zero_of_exp (a := 1 / 2) (b := -1 / 2) (by norm_num) (by simpa using aa_entries (h 1) 0 0)
  have h2 : A.1 1 1 = 0 := zero_of_exp (a := -(1 / 2)) (b := -(-1 / 2)) (by norm_num) (by simpa using aa_entries (h 1) 1 1)
  have := R_B hS ax P hA (-1) (by simp) (fun s => by rw [neg_one_mul]; exact weyl_Ct h1 h2 s)
    (fun s => by rw [neg_one_mul]; exact weyl_Ct (cj_entry h1) (cj_entry h2) s) t v
  rwa [neg_one_mul] at this

end PieceLaw

/-- **The node `PieceLaws`, from `OrbitCont` and `OrbitSmooth`.** -/
theorem pieceLaws_of (hO : OrbitCont Label) (hS : OrbitSmooth Label) : PieceLaws Label := fun _ _ _ ax _ P =>
  { R_mul := fun _ _ hA hC => PieceLaw.R_mul P hA hC
    R_cont := PieceLaw.R_cont P hO ax
    Y_add := PieceLaw.Y_add P
    Y_cont := PieceLaw.Y_cont P hO ax
    T_Y := PieceLaw.T_Y hS ax P
    R_T := fun _ hA => PieceLaw.R_T hS ax P hA
    R_Y := fun _ hA => PieceLaw.R_Y P hA
    R_diag := fun _ hA => PieceLaw.R_diag hS ax P hA
    R_weyl := fun _ hA => PieceLaw.R_weyl hS ax P hA
    B_Y := PieceLaw.B_Y hS ax P }

end Recon
