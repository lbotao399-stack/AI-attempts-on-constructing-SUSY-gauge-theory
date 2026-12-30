import LatticeDag.Checks.FieldsModel
import LatticeDag.Charges
import GoT.Lib.Shrink
import LatticeDag.Checks.SectorModel

/-!
# One theory with two vacua that satisfies many leaves at once

The field of a label `V` is the number `± l V ∫ h`, with one sign in each of two vacua. All expectation values of one field are zero, as in
`Renormalization.corr`, and two-point functions are not zero. `joint` lists what holds at once for one `S, G, o, M`.
Not satisfied: `LogLower`, `FreeLimit`; hence the anomaly fields `F, F̄`, the currents and the stress tensor are zero here.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Module LatticeDag.FieldNodes

namespace Joint
open LatticeDag.FieldNodes.Model (ops integral_bound form_eq val_reflected val_moved val_append square star_apply)

variable (l : Label →ₗ[ℂ] ℂ) (W : Label)

/-- `1` for even `k`, `0` for odd `k`. -/
def ev (k : ℕ) : ℂ := (1 + (-1) ^ k) / 2

def G : Points := fun k x => ev k • Model.G l k x
def S : Schwinger := fun k V f => ev k * Model.S l k V f

theorem G_apply (k) (x : Fin k → E4) (V : Fin k → Label) : G l k x V = ev k * ∏ j, l (V j) := by
  simp [G, Model.G_apply]

theorem val_S (w : Wd) : val (S l) w = (val (Model.S l) w + val (Model.S (-l)) w) / 2 := by
  simp only [val, S, Model.S, ev, LinearMap.neg_apply, neg_mul, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  ring

theorem form_S {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Wd) (K : Fin m → Wd) :
    form (S l) c d F K = (form (Model.S l) c d F K + form (Model.S (-l)) c d F K) / 2 := by
  simp only [form, val_S, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {l W} {hl : ∀ n, W ∉ Label.dim n → ∀ V ∈ Label.dim n, l V = 0}

theorem mem_null {V : Label} (h : l V = 0) : V ∈ null (G l) := fun k i V' x _ => by
  rw [G_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self, h]), mul_zero]

theorem null_mem (hW : l W = 1) {V : Label} (h : V ∈ null (G l)) : l V = 0 := by
  have := h 2 0 (fun _ => W) ![0, e0] (by
    intro i j hij
    have : (e0 : E4) ≠ 0 := fun h => by simpa [e0] using congrFun h 0
    fin_cases i <;> fin_cases j <;> simp_all)
  rw [G_apply] at this
  simpa [ev, Fin.prod_univ_two, hW, Function.update] using this

theorem ops_neg : ops (-l) (-W) (fun n h V hV => by
    rw [LinearMap.neg_apply, hl n (fun h' => h (neg_mem h')) V hV, neg_zero]) = ops l W hl := by
  have e : (ops (-l) (-W) (fun n h V hV => by
    rw [LinearMap.neg_apply, hl n (fun h' => h (neg_mem h')) V hV, neg_zero])).star = (ops l W hl).star := by
    ext V : 1
    change conj ((-l) V) • (-W) = conj (l V) • W
    simp
  unfold ops at e ⊢
  simp only at e
  congr

theorem refl_neg (hW : l W = 1) {w w' : Wd} (r : Reflected (ops l W hl) w w') :
    val (Model.S (-l)) w' = conj (val (Model.S (-l)) w) := by
  rw [← ops_neg] at r
  exact val_reflected (by simp [hW]) r

theorem clauses (hW : l W = 1) : Axioms (S l) (G l) (ops l W hl) := by
  have A := Model.clauses (hl := hl) hW
  have hW' : (-l) (-W) = 1 := by simp [hW]
  have B := Model.clauses (l := -l) (W := -W) (hl := fun n h V hV => by
    rw [LinearMap.neg_apply, hl n (fun h' => h (neg_mem h')) V hV, neg_zero]) hW'
  rw [ops_neg] at B
  refine ⟨⟨fun V f => ?_, fun k V => ?_, fun k V f h => ?_, fun k i j h V x hx p => ?_, fun k i j h V x hx p q => ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [S, Model.S, ev]
  · simp only [G_apply]; exact contDiffOn_const
  · simp only [S, G, MultilinearMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, A.points.kernel k V f h]
  · simp only [G, MultilinearMap.smul_apply, A.points.even k i j h V x hx p]
  · simp only [G, MultilinearMap.smul_apply, A.points.odd k i j h V x hx p q, smul_neg]
  · intro k y x V hx; simp only [G, MultilinearMap.smul_apply, A.trans k y x V hx]
  · intro k a b _ _ x x' _ _ V; simp only [G_apply]; rfl
  · exact fun _ V hV => hV
  · intro a b a' b' _ _ V
    change (ops l W hl).star V - (ops l W hl).star V ∈ _
    rw [sub_self]; exact zero_mem _
  · intro k j V x μ hx
    simp only [G_apply]
    have z : ∏ a, l (Function.update V j ((ops l W hl).der μ (V j)) a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Function.update_self]; exact map_zero l)
    rw [z, mul_zero]
    exact hasDerivAt_const _ _
  · intro n c F F' p r
    rw [form_S]
    have a := A.refl.positive n c F F' p r
    have b := B.refl.positive n c F F' p r
    have : ((form (Model.S l) c c F' F + form (Model.S (-l)) c c F' F) / 2).re =
        ((form (Model.S l) c c F' F).re + (form (Model.S (-l)) c c F' F).re) / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re]
    rw [this]; positivity
  · intro w w' o r
    rw [val_S, val_S, A.refl.real w w' o r, B.refl.real w w' o r, map_div₀, map_add, map_ofNat]
  · intro F F' Ft p r m
    obtain ⟨C, h⟩ := A.refl.bounded F F' Ft p r m
    obtain ⟨C', h'⟩ := B.refl.bounded F F' Ft p r m
    refine ⟨C + C', fun t ht => ?_⟩
    rw [val_S, norm_div]
    have a := h t ht
    have b := h' t ht
    have := norm_add_le (val (Model.S l) (F' ++ Ft t)) (val (Model.S (-l)) (F' ++ Ft t))
    have n1 := norm_nonneg (val (Model.S l) (F' ++ Ft t))
    have n2 := norm_nonneg (val (Model.S (-l)) (F' ++ Ft t))
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  · exact fun V hV => mem_null (by rw [star_apply hW, null_mem hW hV, map_zero])
  · exact fun V => mem_null (by rw [map_sub, star_apply hW, star_apply hW, conj_conj, sub_self])
  · intro V
    obtain ⟨C, s, C0, b⟩ := integral_bound
    refine ⟨0, 2 * (‖l V‖ * C), s, fun ε _ _ h _ _ n m c d F F' E K K' E' hF hK => ?_⟩
    -- one vacuum
    have one (k : Label →ₗ[ℂ] ℂ) (nk : ‖k V‖ = ‖l V‖) (re : ∀ {w w' : Wd}, Reflected (ops l W hl) w w' → val (Model.S k) w' = conj (val (Model.S k) w)) :
        ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ (form (Model.S k) c c F' F).re = x ^ 2 ∧ (form (Model.S k) d d K' K).re = y ^ 2 ∧
          ‖form (Model.S k) c d E fun j => (V, h) :: E' j‖ ≤ ‖l V‖ * C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * (x * y) := by
      refine ⟨‖∑ i, c i * val (Model.S k) (F i)‖, ‖∑ j, d j * val (Model.S k) (K j)‖, norm_nonneg _, norm_nonneg _, ?_, ?_, ?_⟩
      · rw [form_eq c c F' F _ fun i => re (hF i).2.1, square]
      · rw [form_eq d d K' K _ fun j => re (hK j).2.1, square]
      · have e1 : form (Model.S k) c d E (fun j => (V, h) :: E' j) =
            conj (∑ i, c i * val (Model.S k) (F i)) * ((k V * ∫ x, h x) * ∑ j, d j * val (Model.S k) (K j)) := by
          rw [form_eq c d E _ (fun i => val (Model.S k) (F i)) fun i => by
            obtain ⟨L, m, r⟩ := (hF i).2.2
            rw [re r, val_moved m]]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : val (Model.S k) ((V, h) :: E' j) = (k V * ∫ x, h x) * val (Model.S k) (K j) := by
            rw [← val_moved (hK j).2.2]; simp [Model.val_eq]
          rw [this]; ring
        rw [e1, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, nk]
        have := mul_le_mul_of_nonneg_left (b h) (norm_nonneg (l V))
        calc _ = ‖l V‖ * ‖∫ x, h x‖ * (‖∑ i, c i * val (Model.S k) (F i)‖ * ‖∑ j, d j * val (Model.S k) (K j)‖) := by ring
          _ ≤ _ := by
            rw [mul_assoc ‖l V‖ C]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    obtain ⟨x, y, x0, y0, hx, hy, h1⟩ := one l rfl fun r => val_reflected hW r
    obtain ⟨x', y', x0', y0', hx', hy', h2⟩ := one (-l) (by simp) fun r => refl_neg hW r
    have half (z w : ℂ) : ((z + w) / 2).re = (z.re + w.re) / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re]
    rw [form_S, form_S l c c, form_S l d d, half, half, hx, hx', hy, hy', pow_zero, div_one, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
    set D := ‖l V‖ * C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h with hD
    have D0 : 0 ≤ D := by
      have := norm_nonneg (l V)
      have : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := apply_nonneg _ _
      positivity
    have cs : x * y + x' * y' ≤ 2 * (√((x ^ 2 + x' ^ 2) / 2) * √((y ^ 2 + y' ^ 2) / 2)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (x * y + x' * y') / 2 ≤ √((x ^ 2 + x' ^ 2) / 2 * ((y ^ 2 + y' ^ 2) / 2)) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg (x * y' - x' * y)]
      linarith
    have tri := norm_add_le (form (Model.S l) c d E fun j => (V, h) :: E' j) (form (Model.S (-l)) c d E fun j => (V, h) :: E' j)
    have : D * (x * y) + D * (x' * y') ≤ D * (2 * (√((x ^ 2 + x' ^ 2) / 2) * √((y ^ 2 + y' ^ 2) / 2))) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left cs D0
    have p0 : 0 ≤ D * (√((x ^ 2 + x' ^ 2) / 2) * √((y ^ 2 + y' ^ 2) / 2)) := by positivity
    calc _ ≤ (D * (x * y) + D * (x' * y')) / 2 := by linarith
      _ ≤ 2 * D * (√((x ^ 2 + x' ^ 2) / 2) * √((y ^ 2 + y' ^ 2) / 2)) := by linarith
      _ = _ := by rw [hD]; ring

/-! ## The theory -/

abbrev Hil := EuclideanSpace ℂ (Fin 2)

def triv : PoincareRep Hil where
  trans _ := LinearIsometryEquiv.refl ℂ Hil
  trans_add _ _ _ := rfl
  trans_continuous _ := continuous_const
  lor := 1
  lor_continuous _ := continuous_const
  covariant _ _ _ := rfl

theorem smooth_all (v : Hil) : v ∈ triv.smooth := (contDiff_const : ContDiff ℝ ∞ fun _ : E4 => v)

theorem P_zero (μ) : triv.P μ = 0 := by
  ext v : 1
  have : triv.gen (EuclideanSpace.single μ 1) v = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun _ : E4 => (v : Hil)) 0 _ = 0
    simp
  unfold PoincareRep.P
  split_ifs <;> rw [LinearMap.smul_apply, this, smul_zero] <;> rfl

theorem energy_one (k) : triv.energy k = 1 := by simp [PoincareRep.energy, P_zero]

/-- The sign of the vacuum. -/
def sg (e : Fin 2) : ℂ := if e = 0 then 1 else -1

/-- The field of the number `z`. -/
def dia (z : ℂ) : Module.End ℂ triv.smooth where
  toFun v := ⟨(WithLp.equiv 2 (Fin 2 → ℂ)).symm fun e => sg e * z * (v : Hil) e, smooth_all _⟩
  map_add' v w := by ext e; simp [mul_add]
  map_smul' c v := by ext e; simp; ring

theorem dia_apply (z v) (e : Fin 2) : ((dia z v : triv.smooth) : Hil) e = sg e * z * (v : Hil) e := rfl

/-- The vacuum of the mixture. -/
def Om : triv.smooth := ⟨(WithLp.equiv 2 (Fin 2 → ℂ)).symm fun _ => ((√2)⁻¹ : ℝ), smooth_all _⟩

theorem Om_apply (e : Fin 2) : (Om : Hil) e = ((√2)⁻¹ : ℝ) := rfl

/-- Labels are numbers, `φ = φ̄ = 1`, all currents are zero. The charges are zero and `a = r = r̄ = 1`. -/
@[reducible] def T (l : Label →ₗ[ℂ] ℂ) : Theory where
  H := Hil
  U := triv
  Ω := Om
  L := ℂ
  dim n := (Label.dim n).map l
  field := LinearMap.mk₂ ℂ (fun z (h : Test) => dia (z * ∫ x, h x))
    (fun a b h => by ext v e; simp [dia_apply]; ring)
    (fun c a h => by ext v e; simp [dia_apply]; ring)
    (fun a h h' => by
      ext v e
      have : ∫ x, (h + h') x = (∫ x, h x) + ∫ x, h' x := integral_add h.integrable h'.integrable
      simp only [this]; simp [dia_apply]; ring)
    (fun c a h => by
      ext v e
      have : ∫ x, (c • h) x = c * ∫ x, h x := integral_const_mul c _
      simp only [this]; simp [dia_apply]; ring)
  der _ := 0
  star := { toFun := conj, map_add' := map_add _, map_smul' := fun c z => by simp }
  rot := 1
  δ _ := 0
  δb _ := 0
  Q _ := 0
  Qb _ := 0
  a := 1
  r := 1
  rb := 1
  φ := (1 : ℂ)
  φb := (1 : ℂ)
  R _ := (0 : ℂ)
  J _ _ := (0 : ℂ)
  Jb _ _ := (0 : ℂ)
  Θ _ _ := (0 : ℂ)

variable (l) in
def M : Mixture where
  T := T l
  read := l
  W k V _ := ev k * ∏ j, l (V j)

theorem field_apply (z : ℂ) (h : Test) : (T l).field z h = dia (z * ∫ x, h x) := rfl

theorem inner_eq (v w : Hil) : ⟪v, w⟫_ℂ = conj (v 0) * w 0 + conj (v 1) * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem prod_dia (L : List ℂ) (v : triv.smooth) (e : Fin 2) :
    (((L.map dia).prod v : triv.smooth) : Hil) e = sg e ^ L.length * L.prod * (v : Hil) e := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, dia_apply, ih]; simp; ring

theorem half : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem vev_eq (L : List ℂ) : ⟪(Om : Hil), ((L.map dia).prod Om : triv.smooth)⟫_ℂ = ev L.length * L.prod := by
  rw [inner_eq, prod_dia, prod_dia, Om_apply, Om_apply, conj_ofReal]
  simp only [sg, if_true, Fin.isValue, one_ne_zero, if_false, one_pow, ev]
  linear_combination ((1 + (-1) ^ L.length) * L.prod) * half

theorem fieldsT (_hW : l W = 1) : Fields (T l) where
  vacuum_norm := by
    have : ‖(Om : Hil)‖ ^ 2 = 1 := by
      have := vev_eq []
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply, List.length_nil, ev, pow_zero] at this
      rw [@inner_self_eq_norm_sq_to_K ℂ] at this
      have h : ((‖(Om : Hil)‖ : ℝ) : ℂ) ^ 2 = 1 := this.trans (by norm_num)
      exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  vacuum_trans _ := rfl
  field_bound z := by
    obtain ⟨C, s, C0, b⟩ := integral_bound
    refine ⟨0, fun k => ⟨‖(z : ℂ)‖ * C, s, fun h v => ?_⟩⟩
    simp only [energy_one, Module.End.one_apply]
    have e : ‖((T l).field z h v : Hil)‖ = ‖(z : ℂ) * ∫ x, h x‖ * ‖(v : Hil)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg ((z : ℂ) * ∫ x, h x)), ← Real.sqrt_mul (sq_nonneg _),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [field_apply, dia_apply, norm_mul, norm_mul]
      have : ‖sg e‖ = 1 := by unfold sg; split_ifs <;> simp
      rw [this]; ring
    rw [e, norm_mul]
    have := mul_le_mul_of_nonneg_left (b h) (norm_nonneg (z : ℂ))
    calc _ ≤ ‖(z : ℂ)‖ * (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) * ‖(v : Hil)‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  field_star z h h' e v w := by
    have i : ∫ x, h' x = conj (∫ x, h x) := by rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall e)
    have s0 (e) : conj (sg e) = sg e := by unfold sg; split_ifs <;> simp
    change ⟪(w : Hil), (dia (z * ∫ x, h x) v : Hil)⟫_ℂ = ⟪(dia (conj z * ∫ x, h' x) w : Hil), (v : Hil)⟫_ℂ
    rw [inner_eq, inner_eq, i]
    simp only [dia_apply, map_mul, conj_conj, s0]
    ring
  field_der z μ h h' e := by
    have i : ∫ x, h' x = 0 := integral_der h h' _ e
    rw [field_apply, field_apply, i, mul_zero, show dia (((T l).der μ z : ℂ) * ∫ x, h x) = dia 0 by
      congr 1; exact zero_mul _]
    have : dia 0 = 0 := by ext v e; simp [dia_apply]
    rw [this, smul_zero]
  field_trans z y h h' e v := by
    have i : ∫ x, h' x = ∫ x, h x := by rw [← integral_add_right_eq_self _ y]; simp only [e]
    change (dia (z * ∫ x, h x) v : Hil) = dia (z * ∫ x, h' x) v
    rw [i]
  cyclic v k s hs := by
    obtain ⟨h, hc, hi⟩ : ∃ h : Test, HasCompactSupport h ∧ ∫ x, h x = 1 := by
      obtain ⟨e, he⟩ := exists_shrinks 0
      exact ⟨e 0, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (he 0).2.2, (he 0).2.1⟩
    refine ⟨v, ?_, by rw [sub_self, map_zero]; exact (norm_zero (E := Hil)).trans_lt hs⟩
    have m0 : Om ∈ (T l).localVectors := Submodule.subset_span ⟨[], by simp, by simp⟩
    have m1 : dia 1 Om ∈ (T l).localVectors := Submodule.subset_span ⟨[((1 : ℂ), h)], by simpa using hc, by
      change dia 1 Om = (dia (1 * ∫ x, h x) * 1) Om
      rw [hi, mul_one, mul_one]⟩
    have e : v = ((√2 : ℝ) * ((v : Hil) 0 + (v : Hil) 1) / 2 : ℂ) • Om + ((√2 : ℝ) * ((v : Hil) 0 - (v : Hil) 1) / 2 : ℂ) • dia 1 Om := by
      have h2 : ((√2 : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, mul_inv_cancel₀ (by positivity)]; simp
      refine Subtype.ext (funext fun e => ?_)
      change (v : Hil) e = ((√2 : ℝ) * ((v : Hil) 0 + (v : Hil) 1) / 2 : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) +
        ((√2 : ℝ) * ((v : Hil) 0 - (v : Hil) 1) / 2 : ℂ) * (sg e * 1 * (((√2)⁻¹ : ℝ) : ℂ))
      fin_cases e <;> simp only [sg, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false, Fin.isValue]
      · linear_combination (-(v : Hil) 0) * h2
      · linear_combination (-(v : Hil) 1) * h2
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ m0) (Submodule.smul_mem _ _ m1)

theorem par_one (z : (T l).L) : (T l).par z = z := rfl

theorem no_odd {z : (T l).L} (h : (T l).par z = -z) : z = 0 := by
  have h' : (z : ℂ) = -z := h
  linear_combination h' / 2

theorem localityT : Locality (T l) where
  local_even z w _ f g _ := by
    refine LinearMap.ext fun v => Subtype.ext (funext fun e => ?_)
    change sg e * (z * ∫ x, f x) * (sg e * (w * ∫ x, g x) * (v : Hil) e) = sg e * (w * ∫ x, g x) * (sg e * (z * ∫ x, f x) * (v : Hil) e)
    ring
  local_odd z w hz _ f g _ := by
    rw [no_odd hz, map_zero, LinearMap.zero_apply, zero_mul, mul_zero, neg_zero]

theorem relativityT : Relativity (T l) where
  spectrum f hf v := by
    change ∫ x, f x • v = 0
    rw [integral_smul_const]
    have z : PoincareRep.symbol f 0 = ∫ x, f x := by simp [PoincareRep.symbol]
    have : (0 : E4) ∉ tsupport (PoincareRep.symbol f) := fun h =>
      Set.disjoint_left.1 hf h ⟨le_rfl, by simp [spaceSq]⟩
    rw [← z, image_eq_zero_of_nmem_tsupport this, zero_smul]
  vacuum_lor _ := rfl
  field_lor z A A' h h' _ e v := by
    have i : ∫ x, h' x = ∫ x, h x := LatticeDag.Sectors.Model.int_lor A h h' e
    change (dia (z * ∫ x, h x) v : Hil) = dia (z * ∫ x, h' x) v
    rw [i]

include hl in
theorem spacesT (hW : l W = 1) : LabelSpaces (T l) where
  dim_mono _ _ h := Submodule.map_mono (labelDim_mono h)
  dim_finite _ := FiniteDimensional.finiteDimensional_submodule (K := ℂ) (V := ℂ) _
  dim_top z := by
    obtain ⟨n, h⟩ := label_exists_dim W
    exact ⟨n, (z : ℂ) • W, Submodule.smul_mem _ _ h, by rw [map_smul, hW]; exact mul_one _⟩
  der_dim _ _ _ _ := zero_mem _
  star_dim n := by
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨(ops l W hl).star V, (ops l W hl).star_dim n V hV, star_apply hW V⟩

theorem rotationsT : LabelRotations (T l) where
  rot_dim _ _ _ h := h
  rot_poly V m := ⟨MvPolynomial.C (m V), fun A B => by simp⟩

theorem builtT (hW : l W = 1) : Built (S l) (G l) (ops l W hl) (M l) where
  euclidean k V f h := by
    rw [(clauses (hl := hl) hW).points.kernel k V f h]
    simp only [G_apply]; rfl
  value k V x _ := (G_apply l k x V).symm
  continues k V := by
    refine ⟨differentiableOn_const _, fun h _ => ?_⟩
    have e : ⟪((M l).T.Ω : (M l).T.H), ((List.ofFn fun j => (M l).T.field ((M l).read (V j)) (h j)).prod (M l).T.Ω : (M l).T.H)⟫_ℂ =
        ev k * ∏ j, (l (V j) * ∫ x, h j x) := by
      have := vev_eq (List.ofFn fun j => l (V j) * ∫ x, h j x)
      rw [List.map_ofFn, List.length_ofFn, List.prod_ofFn] at this
      exact this
    rw [e]
    have c : (fun _ : ℝ => ∫ x : Fin k → E4, (ev k * ∏ j, l (V j)) * ∏ j, h j (x j)) = fun _ => ev k * ∏ j, (l (V j) * ∫ x, h j x) := by
      funext _
      rw [integral_const_mul, Finset.prod_mul_distrib, mul_assoc,
        integral_fintype_prod_eq_prod (𝕜 := ℂ) (Fin k) (E := fun _ => E4) (fun j => h j)]
    change Tendsto (fun _ : ℝ => ∫ x : Fin k → E4, (ev k * ∏ j, l (V j)) * ∏ j, h j (x j)) _ _
    rw [c]; exact tendsto_const_nhds
  onto z := ⟨(show ℂ from z) • W, by
    have h (c : ℂ) : l (c • W) = c := by rw [map_smul, hW, smul_eq_mul, mul_one]
    exact h z⟩
  dim _ := rfl
  ker := by
    ext V
    exact ⟨fun h => mem_null h, fun h => null_mem hW h⟩
  star V := (star_apply hW V).symm
  rot _ _ := rfl
  der _ _ := (map_zero l).symm
  spaces := spacesT (hl := hl) hW
  rotations := rotationsT
  fields := fieldsT hW
  relativity := relativityT
  locality := localityT

/-! ## The leaves about charges, energy and ring -/

open LatticeDag.Charges

theorem energyT : EnergyZero (T l) := by
  intro α' μ α g f ρ τ r _ _ _
  have z (h) : (T l).field (0 : ℂ) h = 0 := by
    change (T l).field 0 h = 0
    simp
  change ⟪(Om : Hil), (((T l).field (0 : ℂ) f * (T l).field (0 : ℂ) g + (T l).field (0 : ℂ) g * (T l).field (0 : ℂ) f) Om : triv.smooth)⟫_ℂ = 0
  simp [z]

theorem chargesT : LabelCharges (T l) ∧ LabelAlgebraT (T l) ∧ ChargeSpinT (T l) ∧ ChargeActionT (T l) := by
  refine ⟨⟨one_pos, fun _ _ _ _ => ⟨zero_mem _, zero_mem _⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals intros
  all_goals simp [dd]

theorem multipletT (h6 : (1 : ℂ) ∈ (Label.dim 6).map l) :
    ChiralLabelsT (T l) ∧ CurrentVariationsT (T l) ∧ ReflectionT (T l) := by
  have b0 (b b') : (T l).bi (fun _ => (0 : ℂ)) b b' = (0 : ℂ) := by
    change ∑ μ, tm μ b b' * (0 : ℂ) = 0
    simp
  have f0 : ∀ α, (T l).lam α = (0 : ℂ) ∧ (T l).lamb α = (0 : ℂ) := fun _ => ⟨rfl, rfl⟩
  have c1 (μ ν) : (T l).C1 μ ν = (0 : ℂ) := by
    change (0 : ℂ) - (if μ = ν then ∑ _μ : Fin 4, (0 : ℂ) else 0) = 0
    simp
  have c3 (μ ν) : (T l).C3 μ ν = (0 : ℂ) := by
    change ∑ ρ, ∑ σ, lc μ ν ρ σ * (0 : ℂ) = 0
    simp
  have t0 (c : ℂ) (α α') : (1 : ℂ) * ∑ ν, tm ν α α' * ((0 : ℂ) + c * 0 + 1 / 4 * 0) = 0 := by simp
  have rc (A B : SL2) (α β : Fin 2) : ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • (T l).bi (fun _ => (0 : ℂ)) α' β' = (0 : ℂ) := by
    refine Finset.sum_eq_zero fun α' _ => Finset.sum_eq_zero fun β' _ => ?_
    rw [b0]; exact mul_zero _
  refine ⟨⟨⟨h6, h6⟩, fun _ => zero_mem _, fun _ => ⟨rfl, rfl⟩, fun A B α β => ((b0 α β).trans (rc A B α β).symm), fun _ => ⟨rfl, rfl⟩⟩,
    ⟨fun α β β' => ?_, fun α β β' => ?_, fun α β β' => ?_, fun α β β' => ?_, fun α' μ α => ?_, fun α μ α' => ?_⟩,
    ⟨⟨1, ?_⟩, ⟨1, fun α β γ => ?_⟩, fun μ ν => ?_⟩⟩
  · change (0 : ℂ) = (T l).bi (fun _ => (0 : ℂ)) β β' - (4 * (1 : ℂ) / 3 * eps α β) * (0 : ℂ)
    rw [b0]; simp
  · change (0 : ℂ) = -(T l).bi (fun _ => (0 : ℂ)) β β' + (4 * (1 : ℂ) / 3 * epsd α β') * (0 : ℂ)
    rw [b0]; simp
  · change (T l).bi (fun _ => (0 : ℂ)) β β' - (T l).bi (fun _ => (0 : ℂ)) α β' = (2 * (1 : ℂ) * eps α β) * (0 : ℂ)
    rw [b0, b0]; simp
  · change (T l).bi (fun _ => (0 : ℂ)) β β' - (T l).bi (fun _ => (0 : ℂ)) β α = (2 * (1 : ℂ) * epsd α β') * (0 : ℂ)
    rw [b0, b0]; simp
  · change (0 : ℂ) = ((1 : ℝ) : ℂ) * ∑ ν, tm ν α α' * ((0 : ℂ) + (1 / 2 : ℂ) * (T l).C1 μ ν + (1 / 4 : ℂ) * (T l).C3 μ ν)
    simp [c1, c3]
  · change (0 : ℂ) = ((1 : ℝ) : ℂ) * ∑ ν, tm ν α α' * ((0 : ℂ) - (1 / 2 : ℂ) * (T l).C1 μ ν + (1 / 4 : ℂ) * (T l).C3 μ ν)
    simp [c1, c3]
  · change conj (1 : ℂ) = (1 : ℂ) * 1
    simp
  · change conj ((T l).bi (fun _ => (0 : ℂ)) β α + (T l).bi (fun _ => (0 : ℂ)) β γ) =
      (1 : ℂ) * ((T l).bi (fun _ => (0 : ℂ)) α β + (T l).bi (fun _ => (0 : ℂ)) γ β)
    rw [b0, b0, b0, b0]; simp
  · change conj (0 : ℂ) = _ * (0 : ℂ)
    simp

/-- The two-point function of `φ` and `φ̄` is not zero and goes to zero like `r⁸`. So the premise and the conclusion of `PowerDecay` hold and
`LogLower` fails. -/
theorem decayT (V Vb : Label) (f g : Test) : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ‖S l 2 ![V, Vb] ![dilate r f, dilate r g]‖ ≤ C * r ^ (2 + c) := by
  refine ⟨6, by norm_num, ‖l V * ∫ x, f x‖ * ‖l Vb * ∫ x, g x‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have r0 : (0 : ℝ) < r := hr
  have i (h : Test) : ∫ x, dilate r h x = (r ^ 4 : ℝ) * ∫ x, h x := by
    simp only [dilate_apply r0.ne']
    rw [Measure.integral_comp_inv_smul_of_nonneg _ _ r0.le]
    simp [finrank_euclideanSpace]
  have e : S l 2 ![V, Vb] ![dilate r f, dilate r g] = (r ^ 8 : ℝ) * ((l V * ∫ x, f x) * (l Vb * ∫ x, g x)) := by
    simp only [S, Model.S, ev, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, i]
    push_cast; ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  have : r ^ ((2 : ℝ) + 6) = r ^ 8 := by rw [show (2 : ℝ) + 6 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [this]

theorem sg_sq (e : Fin 2) : sg e * sg e = 1 := by unfold sg; split_ifs <;> simp

/-- The point splitting of two scalars: `z × w = z w`, no field on the right. -/
def splitT (n m : ℕ) : (T l).ShortDistance n m where
  order := 0
  weight := 0
  δ := 1
  δ_pos := one_pos
  c _ _ := LinearMap.mul ℂ ℂ
  D _ _ := 0
  D_mem _ _ _ _ _ _ := zero_mem _
  r₀ _ := 1
  r₀_pos _ := one_pos
  remainder κ z hz w hw := by
    refine ⟨0, fun x y _ _ _ f g e hf hg _ v u s hs => Eventually.of_forall fun j => ?_⟩
    have h : (T l).field z (f j) ((T l).field w (g j) v) - (z * w : ℂ) • v - (T l).field (0 : ℂ) (e j) v = 0 := by
      refine Subtype.ext (funext fun i => ?_)
      change sg i * (z * ∫ x, f j x) * (sg i * (w * ∫ x, g j x) * (v : Hil) i) - z * w * (v : Hil) i -
        sg i * ((0 : ℂ) * ∫ x, e j x) * (v : Hil) i = 0
      rw [(hf j).2.1, (hg j).2.1]
      linear_combination z * w * (v : Hil) i * sg_sq i
    change ‖⟪(u : Hil), (((T l).field z (f j) ((T l).field w (g j) v) - (z * w : ℂ) • v - (T l).field (0 : ℂ) (e j) v : triv.smooth) : Hil)⟫_ℂ‖ ≤ _
    rw [h]
    simp [hs.le]
  growth κ z _ w _ m := ⟨‖(z * w : ℂ)‖, 0, fun x y _ => by simp; positivity⟩
  continuous _ _ _ _ _ _ := ⟨continuousOn_const, continuousOn_const⟩
  covariant A B _ _ x y x' y' _ _ z _ w _ := by constructor <;> simp

/-- The ring relation with `ξ = 1`: `φ² = 1` in both vacua. -/
theorem ringT : LatticeGap.RingAt (T l) (splitT 6 6) 1 := by
  refine ⟨fun _ => (0 : ℂ), fun _ => (0 : ℂ), 1, 0, one_pos, fun _ => ⟨zero_mem _, fun _ => rfl, fun _ _ _ => (mul_zero _).symm⟩,
    fun s _ => ?_, fun _ _ _ => rfl, ⟨0, fun s _ _ => ?_⟩, fun m => ⟨0, fun s _ _ => ?_⟩⟩
  · have : ((0 : ℂ) - 0 - 0 : ℂ) = 0 := by simp
    change ((0 : ℂ) - 0 - 0 : ℂ) ∈ _
    rw [this]; exact zero_mem _
  · change ‖(1 : ℂ) * 1 - 1‖ ≤ _
    simp
  · have : m (0 : ℂ) = 0 := map_zero m
    constructor <;> simp [this]

/-- The vacuum of the mixture is not unique, and the one-point function of `φ` is zero although `φ² = 1`. -/
theorem means (V : Label) (f : Test) : S l 1 ![V] ![f] = 0 := by simp [S, Model.S, ev]

theorem two_point (V V' : Label) (f g : Test) : S l 2 ![V, V'] ![f, g] = (l V * ∫ x, f x) * (l V' * ∫ x, g x) := by
  simp [S, Model.S, ev, Fin.prod_univ_two]

/-- **One theory with nonzero fields for many clauses at once.** For each label `W` of dimension three with `W ≠ 0` there are one `S`, `G`, `o` and one
mixture `M` such that: the clauses of the lattice limit hold (`Axioms`), `M` is a reconstruction (`Built`, so `Chosen` holds at this point), the vacuum energy
is zero, the leaves about charges and the multiplet hold with `φ = φ̄ ≠ 0`, the ring relation holds with `ξ ≠ 0`, and the bound that `PowerDecay` claims holds.
The currents, the charges and the anomaly are zero, so `LogLower`, `FreeLimit`, `ChargeWitness` with `Θ ≠ 0` are not in this list. -/
theorem joint (hW : l W = 1) (h6 : W ∈ Label.dim 6) :
    W ∉ null (G l) ∧ Axioms (S l) (G l) (ops l W hl) ∧ Built (S l) (G l) (ops l W hl) (M l) ∧
    EnergyZero (M l).T ∧ (M l).read W = (M l).T.φ ∧ (M l).T.φ ≠ 0 ∧
    (LabelCharges (M l).T ∧ LabelAlgebraT (M l).T ∧ ChargeSpinT (M l).T ∧ ChargeActionT (M l).T) ∧
    (ChiralLabelsT (M l).T ∧ CurrentVariationsT (M l).T ∧ ReflectionT (M l).T) ∧
    LatticeGap.RingAt (M l).T (splitT 6 6) 1 ∧
    (∀ f, S l 1 ![W] ![f] = 0) ∧
    (∀ V Vb f g, ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖S l 2 ![V, Vb] ![dilate r f, dilate r g]‖ ≤ C * r ^ (2 + c)) :=
  ⟨fun h => one_ne_zero (hW.symm.trans (null_mem hW h)), clauses hW, builtT hW, energyT, hW, (one_ne_zero : (1 : ℂ) ≠ 0), chargesT, multipletT ⟨W, h6, hW⟩, ringT,
    means W, decayT⟩

/-- Such a model exists for every nonzero label `W` of dimension three. -/
theorem exists_joint (W : Label) (h0 : W ≠ 0) (h6 : W ∈ Label.dim 6) :
    ∃ S G o M, W ∉ null G ∧ Axioms S G o ∧ Built S G o M ∧ EnergyZero M.T ∧ M.read W = M.T.φ ∧ M.T.φ ≠ 0 ∧
      (LabelCharges M.T ∧ LabelAlgebraT M.T ∧ ChargeSpinT M.T ∧ ChargeActionT M.T) ∧
      (ChiralLabelsT M.T ∧ CurrentVariationsT M.T ∧ ReflectionT M.T) ∧ ∃ D : M.T.ShortDistance 6 6, LatticeGap.RingAt M.T D 1 := by
  classical
  obtain ⟨n, hn, min⟩ : ∃ n, W ∈ Label.dim n ∧ ∀ m < n, W ∉ Label.dim m :=
    ⟨Nat.find (label_exists_dim W), Nat.find_spec (label_exists_dim W), fun m h => Nat.find_min (label_exists_dim W) h⟩
  obtain ⟨N, hN, le⟩ : ∃ N : Submodule ℂ Label, W ∉ N ∧ ∀ m < n, Label.dim m ≤ N := by
    rcases n with _ | n
    · exact ⟨⊥, h0, fun m h => absurd h (Nat.not_lt_zero m)⟩
    · exact ⟨Label.dim n, min n n.lt_succ_self, fun m h => labelDim_mono (Nat.le_of_lt_succ h)⟩
  obtain ⟨f, f1, f2⟩ := N.exists_dual_map_eq_bot_of_nmem hN inferInstance
  have h1 : ((f W)⁻¹ • f) W = 1 := inv_mul_cancel₀ f1
  have hl : ∀ m, W ∉ Label.dim m → ∀ V ∈ Label.dim m, ((f W)⁻¹ • f) V = 0 := fun m h V hV => by
    have : f V ∈ N.map f := Submodule.mem_map_of_mem (le m (lt_of_not_ge fun h' => h (labelDim_mono h' hn)) hV)
    rw [f2, Submodule.mem_bot] at this
    rw [LinearMap.smul_apply, this, smul_zero]
  obtain ⟨a, b, c, d, e, g, h, i, j, -⟩ := joint (hl := hl) h1 h6
  exact ⟨_, _, _, _, a, b, c, d, e, g, h, i, _, j⟩

end Joint
